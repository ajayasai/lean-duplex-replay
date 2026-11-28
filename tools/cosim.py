"""Drive source Verilog against a mathematical two-plane, two-subscriber instrument."""
import argparse
import binascii
from collections import Counter, deque
from dataclasses import dataclass, field
from pathlib import Path
import random
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SEED = 0xA61D230B
WORDS = 130


@dataclass(frozen=True)
class Detectors:
    v0: int = 0
    v1: int = 0
    m0: int = 0
    m1: int = 0
    pairs: int = 0xFFFF
    lags: int = 0xFF

    def fields(self):
        return [(self.v0,1), (self.v1,1), (self.m0,4), (self.m1,4), (self.pairs,16), (self.lags,8)]


@dataclass(frozen=True)
class Beat:
    rst: int = 0
    in_valid: int = 0
    cut: int = 0
    a: Detectors = field(default_factory=Detectors)
    b: Detectors = field(default_factory=Detectors)
    t0: int = 1
    t1: int = 1
    retry0: int = 0
    retry1: int = 0


def pack(fields):
    value = 0
    for field_value, width in fields:
        if not 0 <= field_value < (1 << width):
            raise ValueError(f"{field_value} does not fit {width} bits")
        value = (value << width) | field_value
    return value


def stimulus(i):
    return pack([(i.rst,1), (i.in_valid,1), (i.cut,1), *i.a.fields(), *i.b.fields(),
                 (i.t0,1), (i.t1,1), (i.retry0,1), (i.retry1,1)])


class Window:
    """Mathematical chronological sample list. Compute lagged counts at seal time."""

    def __init__(self, pairs=0xFFFF, lags=0xFF):
        self.pairs = pairs
        self.lags = lags
        self.samples = []

    def append(self, d):
        if d.v0:
            self.samples.append(d.m0)
        if d.v1:
            self.samples.append(d.m1)

    def freeze(self, epoch):
        words = [0x40000000 | ((epoch % 4096) << 16) | min(65535, len(self.samples))]
        # Precompute the enabled directed matches for each predecessor/current mask pair.
        pairs = {(p, q): [j for j in range(16) if (self.pairs >> j) & (p >> (j // 4)) &
                          (q >> (j % 4)) & 1] for p in range(16) for q in range(16)}
        for lag in range(1, 9):
            counts = [0] * 16
            if self.lags & (1 << (lag - 1)):
                for prior, current in zip(self.samples, self.samples[lag:]):
                    for j in pairs[prior, current]:
                        counts[j] += 1
            for j, n in enumerate(counts):
                index = 16 * (lag - 1) + j
                words.append(0x80000000 | (index << 17) | ((n > 65535) << 16) | min(65535,n))
        digest = binascii.crc_hqx(b"".join(w.to_bytes(4, "big") for w in words), 0xFFFF)
        return (*words, 0xC0000000 | digest)


class Instrument:
    """Reference frames have unbounded identities; readers acknowledge complete frames."""

    def __init__(self):
        self.coverage = Counter()
        self.reset()

    def reset(self):
        self.epoch = 0
        self.windows = [Window(), Window()]
        self.sources = deque()
        self.source_cursor = 0
        self.assembling = []
        self.published = 0
        self.frames = {}
        self.next_id = [0,0]
        self.cursor = [0,0]

    def edge(self, i):
        if i.rst:
            if self.frames or self.assembling or self.sources:
                self.coverage["reset_busy"] += 1
            self.reset()
            return 0

        old_depth = len(self.frames)
        retired = 0
        valid = [0,0]
        words = [0,0]
        for receiver, ready, retry in [(0,i.t0,i.retry0), (1,i.t1,i.retry1)]:
            seq = self.next_id[receiver]
            pos = self.cursor[receiver]
            if seq not in self.frames:
                continue
            if retry:
                self.coverage[("retry", min(pos,129) if pos in (0,129) else 1)] += 1
                self.cursor[receiver] = 0
                continue
            valid[receiver] = 1
            words[receiver] = self.frames[seq][pos]
            if ready:
                if pos == WORDS - 1:
                    retired += 1
                    self.coverage[f"subscriber{receiver}"] += 1
                    self.next_id[receiver] += 1
                    self.cursor[receiver] = 0
                else:
                    self.cursor[receiver] += 1
            else:
                self.coverage[("stall", 0 if pos == 0 else 2 if pos == 129 else 1)] += 1
        released = [seq for seq in self.frames if seq < min(self.next_id)]
        for seq in released:
            del self.frames[seq]
        if abs(self.next_id[0] - self.next_id[1]) == 2:
            self.coverage["two_ahead"] += 1

        # Publication requires a complete 130-word transfer and becomes visible next edge.
        src_send = bool(self.sources) and len(self.frames) < 2
        src_pop = src_send and self.source_cursor == WORDS - 1
        in_ready = not i.cut or len(self.sources) < 2 or src_pop
        if old_depth == 2 and released and src_send and not self.assembling:
            self.coverage["immediate_reuse"] += 1
            if retired == 2:
                self.coverage["both_retire_reuse"] += 1
        if len(self.sources) == 2 and src_pop and i.in_valid and i.cut:
            self.coverage["cores_rotate"] += 1
        if i.in_valid and not in_ready:
            self.coverage["blocked_cut"] += 1
        if i.in_valid and not i.cut and len(self.frames) == len(self.sources) == 2:
            self.coverage["capture_while_full"] += 1
        if src_send:
            self.assembling.append(self.sources[0][self.source_cursor])
            if src_pop:
                self.frames[self.published] = tuple(self.assembling)
                self.published += 1
                self.sources.popleft()
                self.source_cursor = 0
                self.assembling = []
                self.coverage["published"] += 1
            else:
                self.source_cursor += 1

        if in_ready and i.in_valid:
            self.windows[0].append(i.a)
            self.windows[1].append(i.b)
            if i.cut:
                a, b = (w.freeze(self.epoch) for w in self.windows)
                self.sources.append(tuple((x << 32) | y for x,y in zip(a,b,strict=True)))
                if (a[1] & 0x1FFFF, a[17] & 0x1FFFF) == (0x1FFFF,0xFFFF) and b[0] & 0xFFFF == 2:
                    self.coverage["asymmetric_saturation"] += 1
                self.epoch += 1
                self.windows = [Window(i.a.pairs,i.a.lags), Window(i.b.pairs,i.b.lags)]

        return pack([(int(in_ready),1), (valid[0],1), (valid[1],1), (words[0],64), (words[1],64)])


def generate(path):
    model = Instrument()
    rng = random.Random(SEED)
    cycles = 0
    with path.open("w", encoding="ascii", newline="\n") as f:
        def drive(**fields):
            nonlocal cycles
            i = Beat(**fields)
            pins = model.edge(i)
            f.write(f"{stimulus(i):019x} {pins:033x}\n")
            cycles += 1
            return pins

        def until(done, limit=2400, **fields):
            for _ in range(limit):
                if done():
                    return
                drive(**fields)
            raise AssertionError(f"traffic failed to converge at clock {cycles}")

        def drain():
            until(lambda: not model.sources and not model.assembling and not model.frames)

        def random_plane():
            return Detectors(rng.getrandbits(1), rng.getrandbits(1), rng.getrandbits(4),
                             rng.getrandbits(4), rng.getrandbits(16), rng.getrandbits(8))

        drive(rst=1)
        # Distinct time bases: A has 65,537 ticks, B has only two. Both share the same seal.
        for _ in range(32768):
            drive(in_valid=1, a=Detectors(1,1,1,1))
        drive(in_valid=1, cut=1, a=Detectors(0,1,0,1), b=Detectors(1,1,2,4))
        drain()

        drive(rst=1)
        stop = dict(t0=0,t1=0)
        for _ in range(2):
            drive(in_valid=1,cut=1,a=random_plane(),b=random_plane(),**stop)
        # The source ring is full; the first trailer simultaneously retires and accepts a cut.
        until(lambda: model.source_cursor == 129, **stop)
        drive(in_valid=1,cut=1,a=random_plane(),b=random_plane(),**stop)
        until(lambda: model.published == 2, **stop)
        drive(in_valid=1,cut=1,a=random_plane(),b=random_plane(),**stop)
        drive(in_valid=1,cut=1,a=random_plane(),b=random_plane(),**stop)
        drive(in_valid=1,a=random_plane(),b=random_plane(),**stop)
        # Subscriber 0 completes two frames while subscriber 1 remains at the first header.
        until(lambda: model.next_id[0] == 2, t1=0)
        drive(t1=1,retry1=1)
        until(lambda: model.cursor[1] == 17)
        drive(t1=0)
        drive(t1=1,retry1=1)
        until(lambda: model.cursor[1] == 129)
        drive(t1=0)
        drive(t1=1,retry1=1)
        until(lambda: model.cursor[1] == 129)
        drive()
        drain()

        # Both trailing acknowledgements arrive together while the replay store is full.
        drive(rst=1)
        drive(in_valid=1,cut=1,a=random_plane(),b=random_plane(),**stop)
        drive(in_valid=1,cut=1,a=random_plane(),b=random_plane(),**stop)
        until(lambda: model.published == 2, **stop)
        drive(in_valid=1,cut=1,a=random_plane(),b=random_plane(),**stop)
        until(lambda: model.cursor == [129,129])
        drive()
        # Reset cancels the remaining publication and the just-started partial assembly.
        drive(rst=1)
        for _ in range(12000):
            drive(in_valid=rng.randrange(5) != 0, cut=rng.randrange(41) == 0,
                  a=random_plane(), b=random_plane(), t0=rng.randrange(4) != 0,
                  t1=rng.randrange(3) != 0, retry0=rng.randrange(300) == 0,
                  retry1=rng.randrange(400) == 0)
        drain()

    required = ["reset_busy", "two_ahead", "immediate_reuse", "both_retire_reuse", "cores_rotate", "blocked_cut",
                "capture_while_full", "asymmetric_saturation", *(("retry", k) for k in (0,1,129)),
                *(("stall", k) for k in (0,1,2))]
    if any(not model.coverage[key] for key in required):
        raise AssertionError(f"missing scenario coverage: {model.coverage}")
    return cycles, model.coverage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors", type=Path, help="generate the same vectors without running Icarus")
    args = parser.parse_args()
    if args.vectors:
        cycles, coverage = generate(args.vectors)
    else:
        compiler, runtime = shutil.which("iverilog"), shutil.which("vvp")
        if not compiler or not runtime:
            raise SystemExit("Install Icarus Verilog and put iverilog and vvp on PATH")
        with tempfile.TemporaryDirectory(prefix="duplex-replay-") as directory:
            cwd = Path(directory)
            cycles, coverage = generate(cwd / "vectors.txt")
            rtl = [*sorted((ROOT / "rtl").glob("*.v")),
                   *sorted((ROOT / "vendor/photon/rtl").glob("*.v"))]
            subprocess.run([compiler, "-g2012", "-s", "tb", "-o", "sim.vvp",
                            *rtl, ROOT / "tests/tb.sv"], cwd=cwd, check=True)
            subprocess.run([runtime, "sim.vvp"], cwd=cwd, check=True)
    print(f"{cycles} edges, {coverage['published']} publications, "
          f"{coverage['subscriber0']}/{coverage['subscriber1']} subscriber completions, "
          f"{coverage['immediate_reuse']} same-edge recycling events, seed {SEED:#x}")


if __name__ == "__main__":
    main()
