-- Generated from the complete elaborated RTL.
import Duplex.Types
import Photon.Extracted

namespace Duplex.Net

set_option maxRecDepth 65536

def dr_control
    («rst» : BitVec 1) («sv» : BitVec 1) («t0» : BitVec 1) («t1» : BitVec 1) («retry0» : BitVec 1) («retry1» : BitVec 1) («wr» : BitVec 1) («r0» : BitVec 1) («r1» : BitVec 1) («fill» : BitVec 8) («p0» : BitVec 8) («p1» : BitVec 8) («q0» : BitVec 2) («q1» : BitVec 2) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 2 × BitVec 2 :=
  let w0 : BitVec 1 := BitVec.ofBool (decide («fill» > (129 : BitVec 8)))
  let w1 : BitVec 1 := BitVec.ofBool ((«rst» != 0) || (w0 != 0))
  let w2 : BitVec 1 := BitVec.ofBool (decide («p0» > (129 : BitVec 8)))
  let w3 : BitVec 1 := BitVec.ofBool ((w1 != 0) || (w2 != 0))
  let w4 : BitVec 1 := BitVec.ofBool (decide («p1» > (129 : BitVec 8)))
  let w5 : BitVec 1 := BitVec.ofBool ((w3 != 0) || (w4 != 0))
  let w6 : BitVec 1 := BitVec.ofBool (w5 == (0 : BitVec 1))
  let w7 : BitVec 1 := BitVec.ofBool (w5 == (0 : BitVec 1))
  let w8 : BitVec 1 := BitVec.ofBool («retry0» == (0 : BitVec 1))
  let w9 : BitVec 1 := BitVec.ofBool ((w7 != 0) && (w8 != 0))
  let w10 : BitVec 1 := if «r0» = 1 then (BitVec.extractLsb' 1 1 «q0») else (BitVec.extractLsb' 0 1 «q0»)
  let w11 : BitVec 1 := BitVec.ofBool ((w9 != 0) && (w10 != 0))
  let w12 : BitVec 1 := BitVec.ofBool ((w11 != 0) && («t0» != 0))
  let w13 : BitVec 1 := BitVec.ofBool («p0» == (129 : BitVec 8))
  let w14 : BitVec 1 := BitVec.ofBool ((w12 != 0) && (w13 != 0))
  let w15 : BitVec 2 := if «r0» = 1 then (2 : BitVec 2) else (1 : BitVec 2)
  let w16 : BitVec 2 := ~~~w15
  let w17 : BitVec 2 := «q0» &&& w16
  let w18 : BitVec 2 := if w14 = 1 then w17 else «q0»
  let w19 : BitVec 1 := if «wr» = 1 then (BitVec.extractLsb' 1 1 w18) else (BitVec.extractLsb' 0 1 w18)
  let w20 : BitVec 1 := BitVec.ofBool (w5 == (0 : BitVec 1))
  let w21 : BitVec 1 := BitVec.ofBool («retry1» == (0 : BitVec 1))
  let w22 : BitVec 1 := BitVec.ofBool ((w20 != 0) && (w21 != 0))
  let w23 : BitVec 1 := if «r1» = 1 then (BitVec.extractLsb' 1 1 «q1») else (BitVec.extractLsb' 0 1 «q1»)
  let w24 : BitVec 1 := BitVec.ofBool ((w22 != 0) && (w23 != 0))
  let w25 : BitVec 1 := BitVec.ofBool ((w24 != 0) && («t1» != 0))
  let w26 : BitVec 1 := BitVec.ofBool («p1» == (129 : BitVec 8))
  let w27 : BitVec 1 := BitVec.ofBool ((w25 != 0) && (w26 != 0))
  let w28 : BitVec 2 := if «r1» = 1 then (2 : BitVec 2) else (1 : BitVec 2)
  let w29 : BitVec 2 := ~~~w28
  let w30 : BitVec 2 := «q1» &&& w29
  let w31 : BitVec 2 := if w27 = 1 then w30 else «q1»
  let w32 : BitVec 1 := if «wr» = 1 then (BitVec.extractLsb' 1 1 w31) else (BitVec.extractLsb' 0 1 w31)
  let w33 : BitVec 1 := BitVec.ofBool ((w19 != 0) || (w32 != 0))
  let w34 : BitVec 1 := BitVec.ofBool (w33 == (0 : BitVec 1))
  let w35 : BitVec 1 := BitVec.ofBool ((w6 != 0) && (w34 != 0))
  let w36 : BitVec 1 := BitVec.ofBool ((w35 != 0) && («sv» != 0))
  let w37 : BitVec 1 := BitVec.ofBool («fill» == (129 : BitVec 8))
  let w38 : BitVec 1 := BitVec.ofBool ((w36 != 0) && (w37 != 0))
  let w39 : BitVec 1 := «wr» ^^^ w38
  let w40 : BitVec 1 := if w5 = 1 then (0 : BitVec 1) else w39
  let w41 : BitVec 1 := «r0» ^^^ w14
  let w42 : BitVec 1 := if w5 = 1 then (0 : BitVec 1) else w41
  let w43 : BitVec 1 := «r1» ^^^ w27
  let w44 : BitVec 1 := if w5 = 1 then (0 : BitVec 1) else w43
  let w45 : BitVec 1 := BitVec.ofBool ((w5 != 0) || (w38 != 0))
  let w46 : BitVec 8 := «fill» + (1 : BitVec 8)
  let w47 : BitVec 8 := if w36 = 1 then w46 else «fill»
  let w48 : BitVec 8 := if w45 = 1 then (0 : BitVec 8) else w47
  let w49 : BitVec 1 := BitVec.ofBool ((w5 != 0) || («retry0» != 0))
  let w50 : BitVec 1 := BitVec.ofBool ((w49 != 0) || (w14 != 0))
  let w51 : BitVec 8 := «p0» + (1 : BitVec 8)
  let w52 : BitVec 8 := if w12 = 1 then w51 else «p0»
  let w53 : BitVec 8 := if w50 = 1 then (0 : BitVec 8) else w52
  let w54 : BitVec 1 := BitVec.ofBool ((w5 != 0) || («retry1» != 0))
  let w55 : BitVec 1 := BitVec.ofBool ((w54 != 0) || (w27 != 0))
  let w56 : BitVec 8 := «p1» + (1 : BitVec 8)
  let w57 : BitVec 8 := if w25 = 1 then w56 else «p1»
  let w58 : BitVec 8 := if w55 = 1 then (0 : BitVec 8) else w57
  let w59 : BitVec 2 := if «wr» = 1 then (2 : BitVec 2) else (1 : BitVec 2)
  let w60 : BitVec 2 := if w38 = 1 then w59 else (0 : BitVec 2)
  let w61 : BitVec 2 := w18 ||| w60
  let w62 : BitVec 2 := if w5 = 1 then (0 : BitVec 2) else w61
  let w63 : BitVec 2 := w31 ||| w60
  let w64 : BitVec 2 := if w5 = 1 then (0 : BitVec 2) else w63
  (w35, w11, w24, w36, w38, w14, w27, w40, w42, w44, w48, w53, w58, w62, w64)

def dr_span2
    («old» : BitVec 128) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («idx» : BitVec 1) («i0» : BitVec 1) («i1» : BitVec 1) : BitVec 128 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := ~~~«idx»
  let w1 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w0 != 0))
  let w2 : BitVec 64 := if w1 = 1 then «data» else (BitVec.extractLsb' 0 64 «old»)
  let w3 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w2
  let w4 : BitVec 1 := BitVec.ofBool ((«we» != 0) && («idx» != 0))
  let w5 : BitVec 64 := if w4 = 1 then «data» else (BitVec.extractLsb' 64 64 «old»)
  let w6 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w5
  let w7 : BitVec 64 := if «i0» = 1 then (BitVec.extractLsb' 64 64 «old») else (BitVec.extractLsb' 0 64 «old»)
  let w8 : BitVec 64 := if «i1» = 1 then (BitVec.extractLsb' 64 64 «old») else (BitVec.extractLsb' 0 64 «old»)
  ((w6 ++ w3), w7, w8)

def dr_span8
    («old» : BitVec 512) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («idx» : BitVec 3) («i0» : BitVec 3) («i1» : BitVec 3) : BitVec 512 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := BitVec.ofBool («idx» == (0 : BitVec 3))
  let w1 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w0 != 0))
  let w2 : BitVec 64 := if w1 = 1 then «data» else (BitVec.extractLsb' 0 64 «old»)
  let w3 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w2
  let w4 : BitVec 1 := BitVec.ofBool («idx» == (1 : BitVec 3))
  let w5 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w4 != 0))
  let w6 : BitVec 64 := if w5 = 1 then «data» else (BitVec.extractLsb' 64 64 «old»)
  let w7 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w6
  let w8 : BitVec 1 := BitVec.ofBool («idx» == (2 : BitVec 3))
  let w9 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w8 != 0))
  let w10 : BitVec 64 := if w9 = 1 then «data» else (BitVec.extractLsb' 128 64 «old»)
  let w11 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w10
  let w12 : BitVec 1 := BitVec.ofBool («idx» == (3 : BitVec 3))
  let w13 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w12 != 0))
  let w14 : BitVec 64 := if w13 = 1 then «data» else (BitVec.extractLsb' 192 64 «old»)
  let w15 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w14
  let w16 : BitVec 1 := BitVec.ofBool («idx» == (4 : BitVec 3))
  let w17 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w16 != 0))
  let w18 : BitVec 64 := if w17 = 1 then «data» else (BitVec.extractLsb' 256 64 «old»)
  let w19 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w18
  let w20 : BitVec 1 := BitVec.ofBool («idx» == (5 : BitVec 3))
  let w21 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w20 != 0))
  let w22 : BitVec 64 := if w21 = 1 then «data» else (BitVec.extractLsb' 320 64 «old»)
  let w23 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w22
  let w24 : BitVec 1 := BitVec.ofBool («idx» == (6 : BitVec 3))
  let w25 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w24 != 0))
  let w26 : BitVec 64 := if w25 = 1 then «data» else (BitVec.extractLsb' 384 64 «old»)
  let w27 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w26
  let w28 : BitVec 1 := BitVec.ofBool («idx» == (7 : BitVec 3))
  let w29 : BitVec 1 := BitVec.ofBool ((«we» != 0) && (w28 != 0))
  let w30 : BitVec 64 := if w29 = 1 then «data» else (BitVec.extractLsb' 448 64 «old»)
  let w31 : BitVec 64 := if «rst» = 1 then (0 : BitVec 64) else w30
  let w32 : BitVec 1 := BitVec.ofBool («i0» == (0 : BitVec 3))
  let w33 : BitVec 1 := BitVec.ofBool («i0» == (1 : BitVec 3))
  let w34 : BitVec 1 := BitVec.ofBool («i0» == (2 : BitVec 3))
  let w35 : BitVec 1 := BitVec.ofBool («i0» == (3 : BitVec 3))
  let w36 : BitVec 1 := BitVec.ofBool («i0» == (4 : BitVec 3))
  let w37 : BitVec 1 := BitVec.ofBool («i0» == (5 : BitVec 3))
  let w38 : BitVec 1 := BitVec.ofBool («i0» == (6 : BitVec 3))
  let w39 : BitVec 64 := if w38 = 1 then (BitVec.extractLsb' 384 64 «old») else (BitVec.extractLsb' 448 64 «old»)
  let w40 : BitVec 64 := if w37 = 1 then (BitVec.extractLsb' 320 64 «old») else w39
  let w41 : BitVec 64 := if w36 = 1 then (BitVec.extractLsb' 256 64 «old») else w40
  let w42 : BitVec 64 := if w35 = 1 then (BitVec.extractLsb' 192 64 «old») else w41
  let w43 : BitVec 64 := if w34 = 1 then (BitVec.extractLsb' 128 64 «old») else w42
  let w44 : BitVec 64 := if w33 = 1 then (BitVec.extractLsb' 64 64 «old») else w43
  let w45 : BitVec 64 := if w32 = 1 then (BitVec.extractLsb' 0 64 «old») else w44
  let w46 : BitVec 1 := BitVec.ofBool («i1» == (0 : BitVec 3))
  let w47 : BitVec 1 := BitVec.ofBool («i1» == (1 : BitVec 3))
  let w48 : BitVec 1 := BitVec.ofBool («i1» == (2 : BitVec 3))
  let w49 : BitVec 1 := BitVec.ofBool («i1» == (3 : BitVec 3))
  let w50 : BitVec 1 := BitVec.ofBool («i1» == (4 : BitVec 3))
  let w51 : BitVec 1 := BitVec.ofBool («i1» == (5 : BitVec 3))
  let w52 : BitVec 1 := BitVec.ofBool («i1» == (6 : BitVec 3))
  let w53 : BitVec 64 := if w52 = 1 then (BitVec.extractLsb' 384 64 «old») else (BitVec.extractLsb' 448 64 «old»)
  let w54 : BitVec 64 := if w51 = 1 then (BitVec.extractLsb' 320 64 «old») else w53
  let w55 : BitVec 64 := if w50 = 1 then (BitVec.extractLsb' 256 64 «old») else w54
  let w56 : BitVec 64 := if w49 = 1 then (BitVec.extractLsb' 192 64 «old») else w55
  let w57 : BitVec 64 := if w48 = 1 then (BitVec.extractLsb' 128 64 «old») else w56
  let w58 : BitVec 64 := if w47 = 1 then (BitVec.extractLsb' 64 64 «old») else w57
  let w59 : BitVec 64 := if w46 = 1 then (BitVec.extractLsb' 0 64 «old») else w58
  ((w31 ++ w27 ++ w23 ++ w19 ++ w15 ++ w11 ++ w7 ++ w3), w45, w59)

def link_dr_span16
    (dr_span8 : BitVec 512 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 3 → BitVec 3 → BitVec 3 → BitVec 512 × BitVec 64 × BitVec 64)
    («old» : BitVec 1024) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («idx» : BitVec 4) («i0» : BitVec 4) («i1» : BitVec 4) : BitVec 1024 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := ~~~(BitVec.extractLsb' 3 1 «idx»)
  let w1 : BitVec 1 := «we» &&& w0
  let w2 : BitVec 512 × BitVec 64 × BitVec 64 := dr_span8 (BitVec.extractLsb' 0 512 «old») «data» «rst» w1 (BitVec.extractLsb' 0 3 «idx») (BitVec.extractLsb' 0 3 «i0») (BitVec.extractLsb' 0 3 «i1»)
  let w3 : BitVec 1 := «we» &&& (BitVec.extractLsb' 3 1 «idx»)
  let w4 : BitVec 512 × BitVec 64 × BitVec 64 := dr_span8 (BitVec.extractLsb' 512 512 «old») «data» «rst» w3 (BitVec.extractLsb' 0 3 «idx») (BitVec.extractLsb' 0 3 «i0») (BitVec.extractLsb' 0 3 «i1»)
  let w5 : BitVec 64 := if (BitVec.extractLsb' 3 1 «i0») = 1 then w4.2.1 else w2.2.1
  let w6 : BitVec 64 := if (BitVec.extractLsb' 3 1 «i1») = 1 then w4.2.2 else w2.2.2
  ((w4.1 ++ w2.1), w5, w6)

def dr_span16 := link_dr_span16 dr_span8

def link_dr_span32
    (dr_span16 : BitVec 1024 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 1024 × BitVec 64 × BitVec 64)
    («old» : BitVec 2048) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («idx» : BitVec 5) («i0» : BitVec 5) («i1» : BitVec 5) : BitVec 2048 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := ~~~(BitVec.extractLsb' 4 1 «idx»)
  let w1 : BitVec 1 := «we» &&& w0
  let w2 : BitVec 1024 × BitVec 64 × BitVec 64 := dr_span16 (BitVec.extractLsb' 0 1024 «old») «data» «rst» w1 (BitVec.extractLsb' 0 4 «idx») (BitVec.extractLsb' 0 4 «i0») (BitVec.extractLsb' 0 4 «i1»)
  let w3 : BitVec 1 := «we» &&& (BitVec.extractLsb' 4 1 «idx»)
  let w4 : BitVec 1024 × BitVec 64 × BitVec 64 := dr_span16 (BitVec.extractLsb' 1024 1024 «old») «data» «rst» w3 (BitVec.extractLsb' 0 4 «idx») (BitVec.extractLsb' 0 4 «i0») (BitVec.extractLsb' 0 4 «i1»)
  let w5 : BitVec 64 := if (BitVec.extractLsb' 4 1 «i0») = 1 then w4.2.1 else w2.2.1
  let w6 : BitVec 64 := if (BitVec.extractLsb' 4 1 «i1») = 1 then w4.2.2 else w2.2.2
  ((w4.1 ++ w2.1), w5, w6)

def dr_span32 := link_dr_span32 dr_span16

def link_dr_span64
    (dr_span32 : BitVec 2048 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 5 → BitVec 5 → BitVec 5 → BitVec 2048 × BitVec 64 × BitVec 64)
    («old» : BitVec 4096) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («idx» : BitVec 6) («i0» : BitVec 6) («i1» : BitVec 6) : BitVec 4096 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := ~~~(BitVec.extractLsb' 5 1 «idx»)
  let w1 : BitVec 1 := «we» &&& w0
  let w2 : BitVec 2048 × BitVec 64 × BitVec 64 := dr_span32 (BitVec.extractLsb' 0 2048 «old») «data» «rst» w1 (BitVec.extractLsb' 0 5 «idx») (BitVec.extractLsb' 0 5 «i0») (BitVec.extractLsb' 0 5 «i1»)
  let w3 : BitVec 1 := «we» &&& (BitVec.extractLsb' 5 1 «idx»)
  let w4 : BitVec 2048 × BitVec 64 × BitVec 64 := dr_span32 (BitVec.extractLsb' 2048 2048 «old») «data» «rst» w3 (BitVec.extractLsb' 0 5 «idx») (BitVec.extractLsb' 0 5 «i0») (BitVec.extractLsb' 0 5 «i1»)
  let w5 : BitVec 64 := if (BitVec.extractLsb' 5 1 «i0») = 1 then w4.2.1 else w2.2.1
  let w6 : BitVec 64 := if (BitVec.extractLsb' 5 1 «i1») = 1 then w4.2.2 else w2.2.2
  ((w4.1 ++ w2.1), w5, w6)

def dr_span64 := link_dr_span64 dr_span32

def link_dr_span128
    (dr_span64 : BitVec 4096 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 6 → BitVec 6 → BitVec 6 → BitVec 4096 × BitVec 64 × BitVec 64)
    («old» : BitVec 8192) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («idx» : BitVec 7) («i0» : BitVec 7) («i1» : BitVec 7) : BitVec 8192 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := ~~~(BitVec.extractLsb' 6 1 «idx»)
  let w1 : BitVec 1 := «we» &&& w0
  let w2 : BitVec 4096 × BitVec 64 × BitVec 64 := dr_span64 (BitVec.extractLsb' 0 4096 «old») «data» «rst» w1 (BitVec.extractLsb' 0 6 «idx») (BitVec.extractLsb' 0 6 «i0») (BitVec.extractLsb' 0 6 «i1»)
  let w3 : BitVec 1 := «we» &&& (BitVec.extractLsb' 6 1 «idx»)
  let w4 : BitVec 4096 × BitVec 64 × BitVec 64 := dr_span64 (BitVec.extractLsb' 4096 4096 «old») «data» «rst» w3 (BitVec.extractLsb' 0 6 «idx») (BitVec.extractLsb' 0 6 «i0») (BitVec.extractLsb' 0 6 «i1»)
  let w5 : BitVec 64 := if (BitVec.extractLsb' 6 1 «i0») = 1 then w4.2.1 else w2.2.1
  let w6 : BitVec 64 := if (BitVec.extractLsb' 6 1 «i1») = 1 then w4.2.2 else w2.2.2
  ((w4.1 ++ w2.1), w5, w6)

def dr_span128 := link_dr_span128 dr_span64

def link_dr_bank
    (dr_span128 : BitVec 8192 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 7 → BitVec 7 → BitVec 7 → BitVec 8192 × BitVec 64 × BitVec 64)
    (dr_span2 : BitVec 128 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 128 × BitVec 64 × BitVec 64)
    («old» : BitVec 8320) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («idx» : BitVec 8) («i0» : BitVec 8) («i1» : BitVec 8) : BitVec 8320 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := ~~~(BitVec.extractLsb' 7 1 «idx»)
  let w1 : BitVec 1 := «we» &&& w0
  let w2 : BitVec 8192 × BitVec 64 × BitVec 64 := dr_span128 (BitVec.extractLsb' 0 8192 «old») «data» «rst» w1 (BitVec.extractLsb' 0 7 «idx») (BitVec.extractLsb' 0 7 «i0») (BitVec.extractLsb' 0 7 «i1»)
  let w3 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 1 7 «idx») == (64 : BitVec 7))
  let w4 : BitVec 1 := «we» &&& w3
  let w5 : BitVec 128 × BitVec 64 × BitVec 64 := dr_span2 (BitVec.extractLsb' 8192 128 «old») «data» «rst» w4 (BitVec.extractLsb' 0 1 «idx») (BitVec.extractLsb' 0 1 «i0») (BitVec.extractLsb' 0 1 «i1»)
  let w6 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 1 7 «i0») == (64 : BitVec 7))
  let w7 : BitVec 64 := if w6 = 1 then w5.2.1 else (0 : BitVec 64)
  let w8 : BitVec 64 := if (BitVec.extractLsb' 7 1 «i0») = 1 then w7 else w2.2.1
  let w9 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 1 7 «i1») == (64 : BitVec 7))
  let w10 : BitVec 64 := if w9 = 1 then w5.2.2 else (0 : BitVec 64)
  let w11 : BitVec 64 := if (BitVec.extractLsb' 7 1 «i1») = 1 then w10 else w2.2.2
  ((w5.1 ++ w2.1), w8, w11)

def dr_bank := link_dr_bank dr_span128 dr_span2

def link_dr_store
    (dr_bank : BitVec 8320 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8320 × BitVec 64 × BitVec 64)
    («a» : BitVec 8320) («b» : BitVec 8320) («data» : BitVec 64) («rst» : BitVec 1) («we» : BitVec 1) («wr» : BitVec 1) («idx» : BitVec 8) («r0» : BitVec 1) («i0» : BitVec 8) («r1» : BitVec 1) («i1» : BitVec 8) : BitVec 8320 × BitVec 8320 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := ~~~«wr»
  let w1 : BitVec 1 := «we» &&& w0
  let w2 : BitVec 8320 × BitVec 64 × BitVec 64 := dr_bank «a» «data» «rst» w1 «idx» «i0» «i1»
  let w3 : BitVec 1 := «we» &&& «wr»
  let w4 : BitVec 8320 × BitVec 64 × BitVec 64 := dr_bank «b» «data» «rst» w3 «idx» «i0» «i1»
  let w5 : BitVec 64 := if «r0» = 1 then w4.2.1 else w2.2.1
  let w6 : BitVec 64 := if «r1» = 1 then w4.2.2 else w2.2.2
  (w2.1, w4.1, w5, w6)

def dr_store := link_dr_store dr_bank

def link_duplex_replay
    (acquire : Photon.State → Photon.Inputs → Photon.State × Photon.Pins)
    (dr_control : BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 2 → BitVec 2 → BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 2 × BitVec 2)
    (dr_store : BitVec 8320 → BitVec 8320 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 8 → BitVec 1 → BitVec 8 → BitVec 1 → BitVec 8 → BitVec 8320 × BitVec 8320 × BitVec 64 × BitVec 64)
    (s : State) (i : Inputs) : State × Pins :=
  let w0 : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 2 × BitVec 2 := dr_control i.rst (0 : BitVec 1) i.t0 i.t1 i.retry0 i.retry1 s.wr s.r0 s.r1 s.fill s.p0 s.p1 s.q0 s.q1
  let w1 := acquire s.a {rst := i.rst, in_valid := i.in_valid, cut := i.cut, v0 := i.a_v0, v1 := i.a_v1, m0 := i.a_m0, m1 := i.a_m1, next_pairs := i.a_pairs, next_lags := i.a_lags, out_ready := w0.1}
  let w2 := acquire s.b {rst := i.rst, in_valid := i.in_valid, cut := i.cut, v0 := i.b_v0, v1 := i.b_v1, m0 := i.b_m0, m1 := i.b_m1, next_pairs := i.b_pairs, next_lags := i.b_lags, out_ready := w0.1}
  let w3 : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 2 × BitVec 2 := dr_control i.rst w1.2.out_valid i.t0 i.t1 i.retry0 i.retry1 s.wr s.r0 s.r1 s.fill s.p0 s.p1 s.q0 s.q1
  let w4 : BitVec 8320 × BitVec 8320 × BitVec 64 × BitVec 64 := dr_store s.slot0 s.slot1 (w1.2.out_word ++ w2.2.out_word) i.rst w3.2.2.2.1 s.wr s.fill s.r0 s.p0 s.r1 s.p1
  let w5 : BitVec 64 := if w3.2.1 = 1 then w4.2.2.1 else (0 : BitVec 64)
  let w6 : BitVec 64 := if w3.2.2.1 = 1 then w4.2.2.2 else (0 : BitVec 64)
  ({a := w1.1, b := w2.1, wr := w3.2.2.2.2.2.2.2.1, r0 := w3.2.2.2.2.2.2.2.2.1, r1 := w3.2.2.2.2.2.2.2.2.2.1, fill := w3.2.2.2.2.2.2.2.2.2.2.1, p0 := w3.2.2.2.2.2.2.2.2.2.2.2.1, p1 := w3.2.2.2.2.2.2.2.2.2.2.2.2.1, q0 := w3.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q1 := w3.2.2.2.2.2.2.2.2.2.2.2.2.2.2, slot0 := w4.1, slot1 := w4.2.1}, {in_ready := w1.2.in_ready, v0 := w3.2.1, v1 := w3.2.2.1, w0 := w5, w1 := w6})

def duplex_replay := link_duplex_replay Photon.Net.photon_frames dr_control dr_store

end Duplex.Net
