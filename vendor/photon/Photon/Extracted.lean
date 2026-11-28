-- Generated from Yosys JSON by tools/import_rtl.py.
import Photon.Types

namespace Photon.Net

set_option maxRecDepth 32768

def ph_history
    («history» : BitVec 32) («v0» : BitVec 1) («v1» : BitVec 1) («m0» : BitVec 4) («m1» : BitVec 4) : BitVec 32 × BitVec 32 :=
  let w0 : BitVec 32 := if «v0» = 1 then ((BitVec.extractLsb' 0 28 «history») ++ «m0») else «history»
  let w1 : BitVec 32 := if «v1» = 1 then ((BitVec.extractLsb' 0 28 w0) ++ «m1») else w0
  (w0, w1)

def ph_bin
    («a» : BitVec 17) («b» : BitVec 17) («c» : BitVec 17) («wr» : BitVec 2) («next_wr» : BitVec 2) («take» : BitVec 1) («seal» : BitVec 1) («hit0» : BitVec 1) («hit1» : BitVec 1) : BitVec 17 × BitVec 17 × BitVec 17 :=
  let w0 : BitVec 1 := BitVec.ofBool («next_wr» == (0 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool ((«seal» != 0) && (w0 != 0))
  let w2 : BitVec 1 := BitVec.ofBool («wr» == (0 : BitVec 2))
  let w3 : BitVec 1 := BitVec.ofBool ((«take» != 0) && (w2 != 0))
  let w4 : BitVec 1 := BitVec.ofBool («wr» == (0 : BitVec 2))
  let w5 : BitVec 1 := BitVec.ofBool («wr» == (1 : BitVec 2))
  let w6 : BitVec 17 := if w5 = 1 then «b» else «c»
  let w7 : BitVec 17 := if w4 = 1 then «a» else w6
  let w8 : BitVec 1 := «hit0» ^^^ «hit1»
  let w9 : BitVec 1 := «hit0» &&& «hit1»
  let w10 : BitVec 17 := ((0 : BitVec 1) ++ (BitVec.extractLsb' 0 16 w7)) + ((0 : BitVec 15) ++ w9 ++ w8)
  let w11 : BitVec 16 := if (BitVec.extractLsb' 16 1 w10) = 1 then (65535 : BitVec 16) else (BitVec.extractLsb' 0 16 w10)
  let w12 : BitVec 1 := (BitVec.extractLsb' 16 1 w7) ||| (BitVec.extractLsb' 16 1 w10)
  let w13 : BitVec 17 := if w3 = 1 then (w12 ++ w11) else «a»
  let w14 : BitVec 17 := if w1 = 1 then (0 : BitVec 17) else w13
  let w15 : BitVec 1 := BitVec.ofBool («next_wr» == (1 : BitVec 2))
  let w16 : BitVec 1 := BitVec.ofBool ((«seal» != 0) && (w15 != 0))
  let w17 : BitVec 1 := BitVec.ofBool («wr» == (1 : BitVec 2))
  let w18 : BitVec 1 := BitVec.ofBool ((«take» != 0) && (w17 != 0))
  let w19 : BitVec 17 := if w18 = 1 then (w12 ++ w11) else «b»
  let w20 : BitVec 17 := if w16 = 1 then (0 : BitVec 17) else w19
  let w21 : BitVec 1 := BitVec.ofBool («next_wr» == (2 : BitVec 2))
  let w22 : BitVec 1 := BitVec.ofBool ((«seal» != 0) && (w21 != 0))
  let w23 : BitVec 1 := BitVec.ofBool («wr» == (2 : BitVec 2))
  let w24 : BitVec 1 := BitVec.ofBool ((«take» != 0) && (w23 != 0))
  let w25 : BitVec 17 := if w24 = 1 then (w12 ++ w11) else «c»
  let w26 : BitVec 17 := if w22 = 1 then (0 : BitVec 17) else w25
  (w14, w20, w26)

def ph_crc
    («crc» : BitVec 16) («data» : BitVec 32) : BitVec 16 :=
  let w0 : BitVec 1 := (BitVec.extractLsb' 0 1 «data») ^^^ (BitVec.extractLsb' 4 1 «data»)
  let w1 : BitVec 1 := (BitVec.extractLsb' 11 1 «data») ^^^ (BitVec.extractLsb' 12 1 «data»)
  let w2 : BitVec 1 := (BitVec.extractLsb' 8 1 «data») ^^^ w1
  let w3 : BitVec 1 := w0 ^^^ w2
  let w4 : BitVec 16 := «crc» ^^^ (BitVec.extractLsb' 16 16 «data»)
  let w5 : BitVec 1 := (BitVec.extractLsb' 4 1 w4) ^^^ (BitVec.extractLsb' 6 1 w4)
  let w6 : BitVec 1 := (BitVec.extractLsb' 3 1 w4) ^^^ w5
  let w7 : BitVec 1 := (BitVec.extractLsb' 11 1 w4) ^^^ (BitVec.extractLsb' 12 1 w4)
  let w8 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ w7
  let w9 : BitVec 1 := w6 ^^^ w8
  let w10 : BitVec 1 := w3 ^^^ w9
  let w11 : BitVec 1 := (BitVec.extractLsb' 1 1 «data») ^^^ (BitVec.extractLsb' 5 1 «data»)
  let w12 : BitVec 1 := (BitVec.extractLsb' 12 1 «data») ^^^ (BitVec.extractLsb' 13 1 «data»)
  let w13 : BitVec 1 := (BitVec.extractLsb' 9 1 «data») ^^^ w12
  let w14 : BitVec 1 := w11 ^^^ w13
  let w15 : BitVec 1 := (BitVec.extractLsb' 5 1 w4) ^^^ (BitVec.extractLsb' 7 1 w4)
  let w16 : BitVec 1 := (BitVec.extractLsb' 4 1 w4) ^^^ w15
  let w17 : BitVec 1 := (BitVec.extractLsb' 12 1 w4) ^^^ (BitVec.extractLsb' 13 1 w4)
  let w18 : BitVec 1 := (BitVec.extractLsb' 11 1 w4) ^^^ w17
  let w19 : BitVec 1 := w16 ^^^ w18
  let w20 : BitVec 1 := w14 ^^^ w19
  let w21 : BitVec 1 := (BitVec.extractLsb' 2 1 «data») ^^^ (BitVec.extractLsb' 6 1 «data»)
  let w22 : BitVec 1 := (BitVec.extractLsb' 13 1 «data») ^^^ (BitVec.extractLsb' 14 1 «data»)
  let w23 : BitVec 1 := (BitVec.extractLsb' 10 1 «data») ^^^ w22
  let w24 : BitVec 1 := w21 ^^^ w23
  let w25 : BitVec 1 := (BitVec.extractLsb' 6 1 w4) ^^^ (BitVec.extractLsb' 8 1 w4)
  let w26 : BitVec 1 := (BitVec.extractLsb' 5 1 w4) ^^^ w25
  let w27 : BitVec 1 := (BitVec.extractLsb' 13 1 w4) ^^^ (BitVec.extractLsb' 14 1 w4)
  let w28 : BitVec 1 := (BitVec.extractLsb' 12 1 w4) ^^^ w27
  let w29 : BitVec 1 := w26 ^^^ w28
  let w30 : BitVec 1 := w24 ^^^ w29
  let w31 : BitVec 1 := (BitVec.extractLsb' 3 1 «data») ^^^ (BitVec.extractLsb' 7 1 «data»)
  let w32 : BitVec 1 := (BitVec.extractLsb' 14 1 «data») ^^^ (BitVec.extractLsb' 15 1 «data»)
  let w33 : BitVec 1 := (BitVec.extractLsb' 11 1 «data») ^^^ w32
  let w34 : BitVec 1 := w31 ^^^ w33
  let w35 : BitVec 1 := (BitVec.extractLsb' 7 1 w4) ^^^ (BitVec.extractLsb' 9 1 w4)
  let w36 : BitVec 1 := (BitVec.extractLsb' 6 1 w4) ^^^ w35
  let w37 : BitVec 1 := (BitVec.extractLsb' 14 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w38 : BitVec 1 := (BitVec.extractLsb' 13 1 w4) ^^^ w37
  let w39 : BitVec 1 := w36 ^^^ w38
  let w40 : BitVec 1 := w34 ^^^ w39
  let w41 : BitVec 1 := (BitVec.extractLsb' 4 1 «data») ^^^ (BitVec.extractLsb' 8 1 «data»)
  let w42 : BitVec 1 := (BitVec.extractLsb' 15 1 «data») ^^^ (BitVec.extractLsb' 0 1 w4)
  let w43 : BitVec 1 := (BitVec.extractLsb' 12 1 «data») ^^^ w42
  let w44 : BitVec 1 := w41 ^^^ w43
  let w45 : BitVec 1 := (BitVec.extractLsb' 7 1 w4) ^^^ (BitVec.extractLsb' 8 1 w4)
  let w46 : BitVec 1 := (BitVec.extractLsb' 14 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w47 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ w46
  let w48 : BitVec 1 := w45 ^^^ w47
  let w49 : BitVec 1 := w44 ^^^ w48
  let w50 : BitVec 1 := (BitVec.extractLsb' 0 1 «data») ^^^ (BitVec.extractLsb' 4 1 «data»)
  let w51 : BitVec 1 := (BitVec.extractLsb' 5 1 «data») ^^^ (BitVec.extractLsb' 8 1 «data»)
  let w52 : BitVec 1 := w50 ^^^ w51
  let w53 : BitVec 1 := (BitVec.extractLsb' 9 1 «data») ^^^ (BitVec.extractLsb' 11 1 «data»)
  let w54 : BitVec 1 := (BitVec.extractLsb' 13 1 «data») ^^^ (BitVec.extractLsb' 0 1 w4)
  let w55 : BitVec 1 := (BitVec.extractLsb' 12 1 «data») ^^^ w54
  let w56 : BitVec 1 := w53 ^^^ w55
  let w57 : BitVec 1 := w52 ^^^ w56
  let w58 : BitVec 1 := (BitVec.extractLsb' 1 1 w4) ^^^ (BitVec.extractLsb' 3 1 w4)
  let w59 : BitVec 1 := (BitVec.extractLsb' 4 1 w4) ^^^ (BitVec.extractLsb' 6 1 w4)
  let w60 : BitVec 1 := w58 ^^^ w59
  let w61 : BitVec 1 := (BitVec.extractLsb' 8 1 w4) ^^^ (BitVec.extractLsb' 9 1 w4)
  let w62 : BitVec 1 := (BitVec.extractLsb' 12 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w63 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ w62
  let w64 : BitVec 1 := w61 ^^^ w63
  let w65 : BitVec 1 := w60 ^^^ w64
  let w66 : BitVec 1 := w57 ^^^ w65
  let w67 : BitVec 1 := (BitVec.extractLsb' 1 1 «data») ^^^ (BitVec.extractLsb' 5 1 «data»)
  let w68 : BitVec 1 := (BitVec.extractLsb' 6 1 «data») ^^^ (BitVec.extractLsb' 9 1 «data»)
  let w69 : BitVec 1 := w67 ^^^ w68
  let w70 : BitVec 1 := (BitVec.extractLsb' 10 1 «data») ^^^ (BitVec.extractLsb' 12 1 «data»)
  let w71 : BitVec 1 := (BitVec.extractLsb' 13 1 «data») ^^^ (BitVec.extractLsb' 14 1 «data»)
  let w72 : BitVec 1 := w70 ^^^ w71
  let w73 : BitVec 1 := w69 ^^^ w72
  let w74 : BitVec 1 := (BitVec.extractLsb' 1 1 w4) ^^^ (BitVec.extractLsb' 2 1 w4)
  let w75 : BitVec 1 := (BitVec.extractLsb' 4 1 w4) ^^^ (BitVec.extractLsb' 5 1 w4)
  let w76 : BitVec 1 := w74 ^^^ w75
  let w77 : BitVec 1 := (BitVec.extractLsb' 7 1 w4) ^^^ (BitVec.extractLsb' 9 1 w4)
  let w78 : BitVec 1 := (BitVec.extractLsb' 11 1 w4) ^^^ (BitVec.extractLsb' 13 1 w4)
  let w79 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ w78
  let w80 : BitVec 1 := w77 ^^^ w79
  let w81 : BitVec 1 := w76 ^^^ w80
  let w82 : BitVec 1 := w73 ^^^ w81
  let w83 : BitVec 1 := (BitVec.extractLsb' 2 1 «data») ^^^ (BitVec.extractLsb' 6 1 «data»)
  let w84 : BitVec 1 := (BitVec.extractLsb' 7 1 «data») ^^^ (BitVec.extractLsb' 10 1 «data»)
  let w85 : BitVec 1 := w83 ^^^ w84
  let w86 : BitVec 1 := (BitVec.extractLsb' 11 1 «data») ^^^ (BitVec.extractLsb' 13 1 «data»)
  let w87 : BitVec 1 := (BitVec.extractLsb' 14 1 «data») ^^^ (BitVec.extractLsb' 15 1 «data»)
  let w88 : BitVec 1 := w86 ^^^ w87
  let w89 : BitVec 1 := w85 ^^^ w88
  let w90 : BitVec 1 := (BitVec.extractLsb' 2 1 w4) ^^^ (BitVec.extractLsb' 3 1 w4)
  let w91 : BitVec 1 := (BitVec.extractLsb' 5 1 w4) ^^^ (BitVec.extractLsb' 6 1 w4)
  let w92 : BitVec 1 := w90 ^^^ w91
  let w93 : BitVec 1 := (BitVec.extractLsb' 8 1 w4) ^^^ (BitVec.extractLsb' 10 1 w4)
  let w94 : BitVec 1 := (BitVec.extractLsb' 12 1 w4) ^^^ (BitVec.extractLsb' 14 1 w4)
  let w95 : BitVec 1 := (BitVec.extractLsb' 11 1 w4) ^^^ w94
  let w96 : BitVec 1 := w93 ^^^ w95
  let w97 : BitVec 1 := w92 ^^^ w96
  let w98 : BitVec 1 := w89 ^^^ w97
  let w99 : BitVec 1 := (BitVec.extractLsb' 3 1 «data») ^^^ (BitVec.extractLsb' 7 1 «data»)
  let w100 : BitVec 1 := (BitVec.extractLsb' 8 1 «data») ^^^ (BitVec.extractLsb' 11 1 «data»)
  let w101 : BitVec 1 := w99 ^^^ w100
  let w102 : BitVec 1 := (BitVec.extractLsb' 12 1 «data») ^^^ (BitVec.extractLsb' 14 1 «data»)
  let w103 : BitVec 1 := (BitVec.extractLsb' 15 1 «data») ^^^ (BitVec.extractLsb' 0 1 w4)
  let w104 : BitVec 1 := w102 ^^^ w103
  let w105 : BitVec 1 := w101 ^^^ w104
  let w106 : BitVec 1 := (BitVec.extractLsb' 3 1 w4) ^^^ (BitVec.extractLsb' 4 1 w4)
  let w107 : BitVec 1 := (BitVec.extractLsb' 6 1 w4) ^^^ (BitVec.extractLsb' 7 1 w4)
  let w108 : BitVec 1 := w106 ^^^ w107
  let w109 : BitVec 1 := (BitVec.extractLsb' 9 1 w4) ^^^ (BitVec.extractLsb' 11 1 w4)
  let w110 : BitVec 1 := (BitVec.extractLsb' 13 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w111 : BitVec 1 := (BitVec.extractLsb' 12 1 w4) ^^^ w110
  let w112 : BitVec 1 := w109 ^^^ w111
  let w113 : BitVec 1 := w108 ^^^ w112
  let w114 : BitVec 1 := w105 ^^^ w113
  let w115 : BitVec 1 := (BitVec.extractLsb' 4 1 «data») ^^^ (BitVec.extractLsb' 8 1 «data»)
  let w116 : BitVec 1 := (BitVec.extractLsb' 9 1 «data») ^^^ (BitVec.extractLsb' 12 1 «data»)
  let w117 : BitVec 1 := w115 ^^^ w116
  let w118 : BitVec 1 := (BitVec.extractLsb' 13 1 «data») ^^^ (BitVec.extractLsb' 15 1 «data»)
  let w119 : BitVec 1 := (BitVec.extractLsb' 0 1 w4) ^^^ (BitVec.extractLsb' 1 1 w4)
  let w120 : BitVec 1 := w118 ^^^ w119
  let w121 : BitVec 1 := w117 ^^^ w120
  let w122 : BitVec 1 := (BitVec.extractLsb' 4 1 w4) ^^^ (BitVec.extractLsb' 5 1 w4)
  let w123 : BitVec 1 := (BitVec.extractLsb' 7 1 w4) ^^^ (BitVec.extractLsb' 8 1 w4)
  let w124 : BitVec 1 := w122 ^^^ w123
  let w125 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ (BitVec.extractLsb' 12 1 w4)
  let w126 : BitVec 1 := (BitVec.extractLsb' 13 1 w4) ^^^ (BitVec.extractLsb' 14 1 w4)
  let w127 : BitVec 1 := w125 ^^^ w126
  let w128 : BitVec 1 := w124 ^^^ w127
  let w129 : BitVec 1 := w121 ^^^ w128
  let w130 : BitVec 1 := (BitVec.extractLsb' 5 1 «data») ^^^ (BitVec.extractLsb' 9 1 «data»)
  let w131 : BitVec 1 := (BitVec.extractLsb' 10 1 «data») ^^^ (BitVec.extractLsb' 13 1 «data»)
  let w132 : BitVec 1 := w130 ^^^ w131
  let w133 : BitVec 1 := (BitVec.extractLsb' 14 1 «data») ^^^ (BitVec.extractLsb' 0 1 w4)
  let w134 : BitVec 1 := (BitVec.extractLsb' 1 1 w4) ^^^ (BitVec.extractLsb' 2 1 w4)
  let w135 : BitVec 1 := w133 ^^^ w134
  let w136 : BitVec 1 := w132 ^^^ w135
  let w137 : BitVec 1 := (BitVec.extractLsb' 5 1 w4) ^^^ (BitVec.extractLsb' 6 1 w4)
  let w138 : BitVec 1 := (BitVec.extractLsb' 8 1 w4) ^^^ (BitVec.extractLsb' 9 1 w4)
  let w139 : BitVec 1 := w137 ^^^ w138
  let w140 : BitVec 1 := (BitVec.extractLsb' 11 1 w4) ^^^ (BitVec.extractLsb' 13 1 w4)
  let w141 : BitVec 1 := (BitVec.extractLsb' 14 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w142 : BitVec 1 := w140 ^^^ w141
  let w143 : BitVec 1 := w139 ^^^ w142
  let w144 : BitVec 1 := w136 ^^^ w143
  let w145 : BitVec 1 := (BitVec.extractLsb' 10 1 «data») ^^^ (BitVec.extractLsb' 11 1 «data»)
  let w146 : BitVec 1 := (BitVec.extractLsb' 6 1 «data») ^^^ w145
  let w147 : BitVec 1 := (BitVec.extractLsb' 14 1 «data») ^^^ (BitVec.extractLsb' 15 1 «data»)
  let w148 : BitVec 1 := (BitVec.extractLsb' 1 1 w4) ^^^ (BitVec.extractLsb' 2 1 w4)
  let w149 : BitVec 1 := w147 ^^^ w148
  let w150 : BitVec 1 := w146 ^^^ w149
  let w151 : BitVec 1 := (BitVec.extractLsb' 3 1 w4) ^^^ (BitVec.extractLsb' 6 1 w4)
  let w152 : BitVec 1 := (BitVec.extractLsb' 7 1 w4) ^^^ (BitVec.extractLsb' 9 1 w4)
  let w153 : BitVec 1 := w151 ^^^ w152
  let w154 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ (BitVec.extractLsb' 12 1 w4)
  let w155 : BitVec 1 := (BitVec.extractLsb' 14 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w156 : BitVec 1 := w154 ^^^ w155
  let w157 : BitVec 1 := w153 ^^^ w156
  let w158 : BitVec 1 := w150 ^^^ w157
  let w159 : BitVec 1 := (BitVec.extractLsb' 4 1 «data») ^^^ (BitVec.extractLsb' 7 1 «data»)
  let w160 : BitVec 1 := (BitVec.extractLsb' 0 1 «data») ^^^ w159
  let w161 : BitVec 1 := (BitVec.extractLsb' 15 1 «data») ^^^ (BitVec.extractLsb' 0 1 w4)
  let w162 : BitVec 1 := (BitVec.extractLsb' 8 1 «data») ^^^ w161
  let w163 : BitVec 1 := w160 ^^^ w162
  let w164 : BitVec 1 := (BitVec.extractLsb' 6 1 w4) ^^^ (BitVec.extractLsb' 7 1 w4)
  let w165 : BitVec 1 := (BitVec.extractLsb' 2 1 w4) ^^^ w164
  let w166 : BitVec 1 := (BitVec.extractLsb' 8 1 w4) ^^^ (BitVec.extractLsb' 12 1 w4)
  let w167 : BitVec 1 := (BitVec.extractLsb' 13 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w168 : BitVec 1 := w166 ^^^ w167
  let w169 : BitVec 1 := w165 ^^^ w168
  let w170 : BitVec 1 := w163 ^^^ w169
  let w171 : BitVec 1 := (BitVec.extractLsb' 5 1 «data») ^^^ (BitVec.extractLsb' 8 1 «data»)
  let w172 : BitVec 1 := (BitVec.extractLsb' 1 1 «data») ^^^ w171
  let w173 : BitVec 1 := (BitVec.extractLsb' 0 1 w4) ^^^ (BitVec.extractLsb' 1 1 w4)
  let w174 : BitVec 1 := (BitVec.extractLsb' 9 1 «data») ^^^ w173
  let w175 : BitVec 1 := w172 ^^^ w174
  let w176 : BitVec 1 := (BitVec.extractLsb' 7 1 w4) ^^^ (BitVec.extractLsb' 8 1 w4)
  let w177 : BitVec 1 := (BitVec.extractLsb' 3 1 w4) ^^^ w176
  let w178 : BitVec 1 := (BitVec.extractLsb' 13 1 w4) ^^^ (BitVec.extractLsb' 14 1 w4)
  let w179 : BitVec 1 := (BitVec.extractLsb' 9 1 w4) ^^^ w178
  let w180 : BitVec 1 := w177 ^^^ w179
  let w181 : BitVec 1 := w175 ^^^ w180
  let w182 : BitVec 1 := (BitVec.extractLsb' 6 1 «data») ^^^ (BitVec.extractLsb' 9 1 «data»)
  let w183 : BitVec 1 := (BitVec.extractLsb' 2 1 «data») ^^^ w182
  let w184 : BitVec 1 := (BitVec.extractLsb' 1 1 w4) ^^^ (BitVec.extractLsb' 2 1 w4)
  let w185 : BitVec 1 := (BitVec.extractLsb' 10 1 «data») ^^^ w184
  let w186 : BitVec 1 := w183 ^^^ w185
  let w187 : BitVec 1 := (BitVec.extractLsb' 8 1 w4) ^^^ (BitVec.extractLsb' 9 1 w4)
  let w188 : BitVec 1 := (BitVec.extractLsb' 4 1 w4) ^^^ w187
  let w189 : BitVec 1 := (BitVec.extractLsb' 14 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w190 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ w189
  let w191 : BitVec 1 := w188 ^^^ w190
  let w192 : BitVec 1 := w186 ^^^ w191
  let w193 : BitVec 1 := (BitVec.extractLsb' 3 1 «data») ^^^ (BitVec.extractLsb' 7 1 «data»)
  let w194 : BitVec 1 := (BitVec.extractLsb' 11 1 «data») ^^^ (BitVec.extractLsb' 2 1 w4)
  let w195 : BitVec 1 := (BitVec.extractLsb' 10 1 «data») ^^^ w194
  let w196 : BitVec 1 := w193 ^^^ w195
  let w197 : BitVec 1 := (BitVec.extractLsb' 5 1 w4) ^^^ (BitVec.extractLsb' 9 1 w4)
  let w198 : BitVec 1 := (BitVec.extractLsb' 3 1 w4) ^^^ w197
  let w199 : BitVec 1 := (BitVec.extractLsb' 11 1 w4) ^^^ (BitVec.extractLsb' 15 1 w4)
  let w200 : BitVec 1 := (BitVec.extractLsb' 10 1 w4) ^^^ w199
  let w201 : BitVec 1 := w198 ^^^ w200
  let w202 : BitVec 1 := w196 ^^^ w201
  (w202 ++ w192 ++ w181 ++ w170 ++ w158 ++ w144 ++ w129 ++ w114 ++ w98 ++ w82 ++ w66 ++ w49 ++ w40 ++ w30 ++ w20 ++ w10)

def ph_ring
    («rst» : BitVec 1) («valid» : BitVec 1) («cut» : BitVec 1) («ready» : BitVec 1) («wr» : BitVec 2) («rd» : BitVec 2) («count» : BitVec 2) («pos» : BitVec 8) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 2 × BitVec 2 × BitVec 2 × BitVec 8 :=
  let w0 : BitVec 1 := BitVec.ofBool («wr» == (3 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool ((«rst» != 0) || (w0 != 0))
  let w2 : BitVec 1 := BitVec.ofBool («rd» == (3 : BitVec 2))
  let w3 : BitVec 1 := BitVec.ofBool ((w1 != 0) || (w2 != 0))
  let w4 : BitVec 1 := BitVec.ofBool («count» == (3 : BitVec 2))
  let w5 : BitVec 1 := BitVec.ofBool ((w3 != 0) || (w4 != 0))
  let w6 : BitVec 1 := BitVec.ofBool (decide («pos» > (129 : BitVec 8)))
  let w7 : BitVec 1 := BitVec.ofBool ((w5 != 0) || (w6 != 0))
  let w8 : BitVec 1 := BitVec.ofBool (w7 == (0 : BitVec 1))
  let w9 : BitVec 1 := BitVec.ofBool («cut» == (0 : BitVec 1))
  let w10 : BitVec 1 := BitVec.ofBool («count» != (2 : BitVec 2))
  let w11 : BitVec 1 := BitVec.ofBool ((w9 != 0) || (w10 != 0))
  let w12 : BitVec 1 := BitVec.ofBool (w7 == (0 : BitVec 1))
  let w13 : BitVec 1 := BitVec.ofBool («count» != (0 : BitVec 2))
  let w14 : BitVec 1 := BitVec.ofBool ((w12 != 0) && (w13 != 0))
  let w15 : BitVec 1 := BitVec.ofBool ((w14 != 0) && («ready» != 0))
  let w16 : BitVec 1 := BitVec.ofBool («pos» == (129 : BitVec 8))
  let w17 : BitVec 1 := BitVec.ofBool ((w15 != 0) && (w16 != 0))
  let w18 : BitVec 1 := BitVec.ofBool ((w11 != 0) || (w17 != 0))
  let w19 : BitVec 1 := BitVec.ofBool ((w8 != 0) && (w18 != 0))
  let w20 : BitVec 1 := BitVec.ofBool ((«valid» != 0) && (w19 != 0))
  let w21 : BitVec 1 := BitVec.ofBool ((w20 != 0) && («cut» != 0))
  let w22 : BitVec 1 := BitVec.ofBool («wr» == (2 : BitVec 2))
  let w23 : BitVec 2 := «wr» + (1 : BitVec 2)
  let w24 : BitVec 2 := if w22 = 1 then (0 : BitVec 2) else w23
  let w25 : BitVec 2 := if w21 = 1 then w24 else «wr»
  let w26 : BitVec 2 := if w7 = 1 then (0 : BitVec 2) else w25
  let w27 : BitVec 1 := BitVec.ofBool («rd» == (2 : BitVec 2))
  let w28 : BitVec 2 := «rd» + (1 : BitVec 2)
  let w29 : BitVec 2 := if w27 = 1 then (0 : BitVec 2) else w28
  let w30 : BitVec 2 := if w17 = 1 then w29 else «rd»
  let w31 : BitVec 2 := if w7 = 1 then (0 : BitVec 2) else w30
  let w32 : BitVec 1 := BitVec.ofBool (w17 == (0 : BitVec 1))
  let w33 : BitVec 1 := BitVec.ofBool ((w21 != 0) && (w32 != 0))
  let w34 : BitVec 2 := «count» + (1 : BitVec 2)
  let w35 : BitVec 1 := BitVec.ofBool (w21 == (0 : BitVec 1))
  let w36 : BitVec 1 := BitVec.ofBool ((w17 != 0) && (w35 != 0))
  let w37 : BitVec 2 := «count» - (1 : BitVec 2)
  let w38 : BitVec 2 := if w36 = 1 then w37 else «count»
  let w39 : BitVec 2 := if w33 = 1 then w34 else w38
  let w40 : BitVec 2 := if w7 = 1 then (0 : BitVec 2) else w39
  let w41 : BitVec 1 := BitVec.ofBool (w14 == (0 : BitVec 1))
  let w42 : BitVec 1 := BitVec.ofBool ((w7 != 0) || (w41 != 0))
  let w43 : BitVec 1 := BitVec.ofBool ((w42 != 0) || (w17 != 0))
  let w44 : BitVec 8 := «pos» + (1 : BitVec 8)
  let w45 : BitVec 8 := if w15 = 1 then w44 else «pos»
  let w46 : BitVec 8 := if w43 = 1 then (0 : BitVec 8) else w45
  (w19, w14, w20, w21, w17, w26, w31, w40, w46)

def ph_format
    («pos» : BitVec 8) («meta» : BitVec 28) («bin» : BitVec 17) («crc» : BitVec 16) : BitVec 32 :=
  let w0 : BitVec 1 := BitVec.ofBool («pos» == (0 : BitVec 8))
  let w1 : BitVec 1 := BitVec.ofBool (decide («pos» < (129 : BitVec 8)))
  let w2 : BitVec 8 := «pos» - (1 : BitVec 8)
  let w3 : BitVec 1 := BitVec.ofBool («pos» == (129 : BitVec 8))
  let w4 : BitVec 32 := if w3 = 1 then ((49152 : BitVec 16) ++ «crc») else (0 : BitVec 32)
  let w5 : BitVec 32 := if w1 = 1 then ((128 : BitVec 8) ++ (BitVec.extractLsb' 0 7 w2) ++ «bin») else w4
  let w6 : BitVec 32 := if w0 = 1 then ((4 : BitVec 4) ++ «meta») else w5
  w6

def link_ph_tile
    (ph_bin : BitVec 17 → BitVec 17 → BitVec 17 → BitVec 2 → BitVec 2 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 17 × BitVec 17 × BitVec 17)
    («a» : BitVec 272) («b» : BitVec 272) («c» : BitVec 272) («wr» : BitVec 2) («next_wr» : BitVec 2) («take» : BitVec 1) («seal» : BitVec 1) («v0» : BitVec 1) («v1» : BitVec 1) («m0» : BitVec 4) («m1» : BitVec 4) («p0» : BitVec 4) («p1» : BitVec 4) («pairs» : BitVec 16) («lag_en» : BitVec 1) : BitVec 272 × BitVec 272 × BitVec 272 :=
  let w0 : BitVec 1 := «v0» &&& «lag_en»
  let w1 : BitVec 1 := w0 &&& (BitVec.extractLsb' 0 1 «pairs»)
  let w2 : BitVec 1 := w1 &&& (BitVec.extractLsb' 0 1 «p0»)
  let w3 : BitVec 1 := w2 &&& (BitVec.extractLsb' 0 1 «m0»)
  let w4 : BitVec 1 := «v1» &&& «lag_en»
  let w5 : BitVec 1 := w4 &&& (BitVec.extractLsb' 0 1 «pairs»)
  let w6 : BitVec 1 := w5 &&& (BitVec.extractLsb' 0 1 «p1»)
  let w7 : BitVec 1 := w6 &&& (BitVec.extractLsb' 0 1 «m1»)
  let w8 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 0 17 «a») (BitVec.extractLsb' 0 17 «b») (BitVec.extractLsb' 0 17 «c») «wr» «next_wr» «take» «seal» w3 w7
  let w9 : BitVec 1 := «v0» &&& «lag_en»
  let w10 : BitVec 1 := w9 &&& (BitVec.extractLsb' 1 1 «pairs»)
  let w11 : BitVec 1 := w10 &&& (BitVec.extractLsb' 0 1 «p0»)
  let w12 : BitVec 1 := w11 &&& (BitVec.extractLsb' 1 1 «m0»)
  let w13 : BitVec 1 := «v1» &&& «lag_en»
  let w14 : BitVec 1 := w13 &&& (BitVec.extractLsb' 1 1 «pairs»)
  let w15 : BitVec 1 := w14 &&& (BitVec.extractLsb' 0 1 «p1»)
  let w16 : BitVec 1 := w15 &&& (BitVec.extractLsb' 1 1 «m1»)
  let w17 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 17 17 «a») (BitVec.extractLsb' 17 17 «b») (BitVec.extractLsb' 17 17 «c») «wr» «next_wr» «take» «seal» w12 w16
  let w18 : BitVec 1 := «v0» &&& «lag_en»
  let w19 : BitVec 1 := w18 &&& (BitVec.extractLsb' 2 1 «pairs»)
  let w20 : BitVec 1 := w19 &&& (BitVec.extractLsb' 0 1 «p0»)
  let w21 : BitVec 1 := w20 &&& (BitVec.extractLsb' 2 1 «m0»)
  let w22 : BitVec 1 := «v1» &&& «lag_en»
  let w23 : BitVec 1 := w22 &&& (BitVec.extractLsb' 2 1 «pairs»)
  let w24 : BitVec 1 := w23 &&& (BitVec.extractLsb' 0 1 «p1»)
  let w25 : BitVec 1 := w24 &&& (BitVec.extractLsb' 2 1 «m1»)
  let w26 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 34 17 «a») (BitVec.extractLsb' 34 17 «b») (BitVec.extractLsb' 34 17 «c») «wr» «next_wr» «take» «seal» w21 w25
  let w27 : BitVec 1 := «v0» &&& «lag_en»
  let w28 : BitVec 1 := w27 &&& (BitVec.extractLsb' 3 1 «pairs»)
  let w29 : BitVec 1 := w28 &&& (BitVec.extractLsb' 0 1 «p0»)
  let w30 : BitVec 1 := w29 &&& (BitVec.extractLsb' 3 1 «m0»)
  let w31 : BitVec 1 := «v1» &&& «lag_en»
  let w32 : BitVec 1 := w31 &&& (BitVec.extractLsb' 3 1 «pairs»)
  let w33 : BitVec 1 := w32 &&& (BitVec.extractLsb' 0 1 «p1»)
  let w34 : BitVec 1 := w33 &&& (BitVec.extractLsb' 3 1 «m1»)
  let w35 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 51 17 «a») (BitVec.extractLsb' 51 17 «b») (BitVec.extractLsb' 51 17 «c») «wr» «next_wr» «take» «seal» w30 w34
  let w36 : BitVec 1 := «v0» &&& «lag_en»
  let w37 : BitVec 1 := w36 &&& (BitVec.extractLsb' 4 1 «pairs»)
  let w38 : BitVec 1 := w37 &&& (BitVec.extractLsb' 1 1 «p0»)
  let w39 : BitVec 1 := w38 &&& (BitVec.extractLsb' 0 1 «m0»)
  let w40 : BitVec 1 := «v1» &&& «lag_en»
  let w41 : BitVec 1 := w40 &&& (BitVec.extractLsb' 4 1 «pairs»)
  let w42 : BitVec 1 := w41 &&& (BitVec.extractLsb' 1 1 «p1»)
  let w43 : BitVec 1 := w42 &&& (BitVec.extractLsb' 0 1 «m1»)
  let w44 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 68 17 «a») (BitVec.extractLsb' 68 17 «b») (BitVec.extractLsb' 68 17 «c») «wr» «next_wr» «take» «seal» w39 w43
  let w45 : BitVec 1 := «v0» &&& «lag_en»
  let w46 : BitVec 1 := w45 &&& (BitVec.extractLsb' 5 1 «pairs»)
  let w47 : BitVec 1 := w46 &&& (BitVec.extractLsb' 1 1 «p0»)
  let w48 : BitVec 1 := w47 &&& (BitVec.extractLsb' 1 1 «m0»)
  let w49 : BitVec 1 := «v1» &&& «lag_en»
  let w50 : BitVec 1 := w49 &&& (BitVec.extractLsb' 5 1 «pairs»)
  let w51 : BitVec 1 := w50 &&& (BitVec.extractLsb' 1 1 «p1»)
  let w52 : BitVec 1 := w51 &&& (BitVec.extractLsb' 1 1 «m1»)
  let w53 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 85 17 «a») (BitVec.extractLsb' 85 17 «b») (BitVec.extractLsb' 85 17 «c») «wr» «next_wr» «take» «seal» w48 w52
  let w54 : BitVec 1 := «v0» &&& «lag_en»
  let w55 : BitVec 1 := w54 &&& (BitVec.extractLsb' 6 1 «pairs»)
  let w56 : BitVec 1 := w55 &&& (BitVec.extractLsb' 1 1 «p0»)
  let w57 : BitVec 1 := w56 &&& (BitVec.extractLsb' 2 1 «m0»)
  let w58 : BitVec 1 := «v1» &&& «lag_en»
  let w59 : BitVec 1 := w58 &&& (BitVec.extractLsb' 6 1 «pairs»)
  let w60 : BitVec 1 := w59 &&& (BitVec.extractLsb' 1 1 «p1»)
  let w61 : BitVec 1 := w60 &&& (BitVec.extractLsb' 2 1 «m1»)
  let w62 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 102 17 «a») (BitVec.extractLsb' 102 17 «b») (BitVec.extractLsb' 102 17 «c») «wr» «next_wr» «take» «seal» w57 w61
  let w63 : BitVec 1 := «v0» &&& «lag_en»
  let w64 : BitVec 1 := w63 &&& (BitVec.extractLsb' 7 1 «pairs»)
  let w65 : BitVec 1 := w64 &&& (BitVec.extractLsb' 1 1 «p0»)
  let w66 : BitVec 1 := w65 &&& (BitVec.extractLsb' 3 1 «m0»)
  let w67 : BitVec 1 := «v1» &&& «lag_en»
  let w68 : BitVec 1 := w67 &&& (BitVec.extractLsb' 7 1 «pairs»)
  let w69 : BitVec 1 := w68 &&& (BitVec.extractLsb' 1 1 «p1»)
  let w70 : BitVec 1 := w69 &&& (BitVec.extractLsb' 3 1 «m1»)
  let w71 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 119 17 «a») (BitVec.extractLsb' 119 17 «b») (BitVec.extractLsb' 119 17 «c») «wr» «next_wr» «take» «seal» w66 w70
  let w72 : BitVec 1 := «v0» &&& «lag_en»
  let w73 : BitVec 1 := w72 &&& (BitVec.extractLsb' 8 1 «pairs»)
  let w74 : BitVec 1 := w73 &&& (BitVec.extractLsb' 2 1 «p0»)
  let w75 : BitVec 1 := w74 &&& (BitVec.extractLsb' 0 1 «m0»)
  let w76 : BitVec 1 := «v1» &&& «lag_en»
  let w77 : BitVec 1 := w76 &&& (BitVec.extractLsb' 8 1 «pairs»)
  let w78 : BitVec 1 := w77 &&& (BitVec.extractLsb' 2 1 «p1»)
  let w79 : BitVec 1 := w78 &&& (BitVec.extractLsb' 0 1 «m1»)
  let w80 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 136 17 «a») (BitVec.extractLsb' 136 17 «b») (BitVec.extractLsb' 136 17 «c») «wr» «next_wr» «take» «seal» w75 w79
  let w81 : BitVec 1 := «v0» &&& «lag_en»
  let w82 : BitVec 1 := w81 &&& (BitVec.extractLsb' 9 1 «pairs»)
  let w83 : BitVec 1 := w82 &&& (BitVec.extractLsb' 2 1 «p0»)
  let w84 : BitVec 1 := w83 &&& (BitVec.extractLsb' 1 1 «m0»)
  let w85 : BitVec 1 := «v1» &&& «lag_en»
  let w86 : BitVec 1 := w85 &&& (BitVec.extractLsb' 9 1 «pairs»)
  let w87 : BitVec 1 := w86 &&& (BitVec.extractLsb' 2 1 «p1»)
  let w88 : BitVec 1 := w87 &&& (BitVec.extractLsb' 1 1 «m1»)
  let w89 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 153 17 «a») (BitVec.extractLsb' 153 17 «b») (BitVec.extractLsb' 153 17 «c») «wr» «next_wr» «take» «seal» w84 w88
  let w90 : BitVec 1 := «v0» &&& «lag_en»
  let w91 : BitVec 1 := w90 &&& (BitVec.extractLsb' 10 1 «pairs»)
  let w92 : BitVec 1 := w91 &&& (BitVec.extractLsb' 2 1 «p0»)
  let w93 : BitVec 1 := w92 &&& (BitVec.extractLsb' 2 1 «m0»)
  let w94 : BitVec 1 := «v1» &&& «lag_en»
  let w95 : BitVec 1 := w94 &&& (BitVec.extractLsb' 10 1 «pairs»)
  let w96 : BitVec 1 := w95 &&& (BitVec.extractLsb' 2 1 «p1»)
  let w97 : BitVec 1 := w96 &&& (BitVec.extractLsb' 2 1 «m1»)
  let w98 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 170 17 «a») (BitVec.extractLsb' 170 17 «b») (BitVec.extractLsb' 170 17 «c») «wr» «next_wr» «take» «seal» w93 w97
  let w99 : BitVec 1 := «v0» &&& «lag_en»
  let w100 : BitVec 1 := w99 &&& (BitVec.extractLsb' 11 1 «pairs»)
  let w101 : BitVec 1 := w100 &&& (BitVec.extractLsb' 2 1 «p0»)
  let w102 : BitVec 1 := w101 &&& (BitVec.extractLsb' 3 1 «m0»)
  let w103 : BitVec 1 := «v1» &&& «lag_en»
  let w104 : BitVec 1 := w103 &&& (BitVec.extractLsb' 11 1 «pairs»)
  let w105 : BitVec 1 := w104 &&& (BitVec.extractLsb' 2 1 «p1»)
  let w106 : BitVec 1 := w105 &&& (BitVec.extractLsb' 3 1 «m1»)
  let w107 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 187 17 «a») (BitVec.extractLsb' 187 17 «b») (BitVec.extractLsb' 187 17 «c») «wr» «next_wr» «take» «seal» w102 w106
  let w108 : BitVec 1 := «v0» &&& «lag_en»
  let w109 : BitVec 1 := w108 &&& (BitVec.extractLsb' 12 1 «pairs»)
  let w110 : BitVec 1 := w109 &&& (BitVec.extractLsb' 3 1 «p0»)
  let w111 : BitVec 1 := w110 &&& (BitVec.extractLsb' 0 1 «m0»)
  let w112 : BitVec 1 := «v1» &&& «lag_en»
  let w113 : BitVec 1 := w112 &&& (BitVec.extractLsb' 12 1 «pairs»)
  let w114 : BitVec 1 := w113 &&& (BitVec.extractLsb' 3 1 «p1»)
  let w115 : BitVec 1 := w114 &&& (BitVec.extractLsb' 0 1 «m1»)
  let w116 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 204 17 «a») (BitVec.extractLsb' 204 17 «b») (BitVec.extractLsb' 204 17 «c») «wr» «next_wr» «take» «seal» w111 w115
  let w117 : BitVec 1 := «v0» &&& «lag_en»
  let w118 : BitVec 1 := w117 &&& (BitVec.extractLsb' 13 1 «pairs»)
  let w119 : BitVec 1 := w118 &&& (BitVec.extractLsb' 3 1 «p0»)
  let w120 : BitVec 1 := w119 &&& (BitVec.extractLsb' 1 1 «m0»)
  let w121 : BitVec 1 := «v1» &&& «lag_en»
  let w122 : BitVec 1 := w121 &&& (BitVec.extractLsb' 13 1 «pairs»)
  let w123 : BitVec 1 := w122 &&& (BitVec.extractLsb' 3 1 «p1»)
  let w124 : BitVec 1 := w123 &&& (BitVec.extractLsb' 1 1 «m1»)
  let w125 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 221 17 «a») (BitVec.extractLsb' 221 17 «b») (BitVec.extractLsb' 221 17 «c») «wr» «next_wr» «take» «seal» w120 w124
  let w126 : BitVec 1 := «v0» &&& «lag_en»
  let w127 : BitVec 1 := w126 &&& (BitVec.extractLsb' 14 1 «pairs»)
  let w128 : BitVec 1 := w127 &&& (BitVec.extractLsb' 3 1 «p0»)
  let w129 : BitVec 1 := w128 &&& (BitVec.extractLsb' 2 1 «m0»)
  let w130 : BitVec 1 := «v1» &&& «lag_en»
  let w131 : BitVec 1 := w130 &&& (BitVec.extractLsb' 14 1 «pairs»)
  let w132 : BitVec 1 := w131 &&& (BitVec.extractLsb' 3 1 «p1»)
  let w133 : BitVec 1 := w132 &&& (BitVec.extractLsb' 2 1 «m1»)
  let w134 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 238 17 «a») (BitVec.extractLsb' 238 17 «b») (BitVec.extractLsb' 238 17 «c») «wr» «next_wr» «take» «seal» w129 w133
  let w135 : BitVec 1 := «v0» &&& «lag_en»
  let w136 : BitVec 1 := w135 &&& (BitVec.extractLsb' 15 1 «pairs»)
  let w137 : BitVec 1 := w136 &&& (BitVec.extractLsb' 3 1 «p0»)
  let w138 : BitVec 1 := w137 &&& (BitVec.extractLsb' 3 1 «m0»)
  let w139 : BitVec 1 := «v1» &&& «lag_en»
  let w140 : BitVec 1 := w139 &&& (BitVec.extractLsb' 15 1 «pairs»)
  let w141 : BitVec 1 := w140 &&& (BitVec.extractLsb' 3 1 «p1»)
  let w142 : BitVec 1 := w141 &&& (BitVec.extractLsb' 3 1 «m1»)
  let w143 : BitVec 17 × BitVec 17 × BitVec 17 := ph_bin (BitVec.extractLsb' 255 17 «a») (BitVec.extractLsb' 255 17 «b») (BitVec.extractLsb' 255 17 «c») «wr» «next_wr» «take» «seal» w138 w142
  ((w143.1 ++ w134.1 ++ w125.1 ++ w116.1 ++ w107.1 ++ w98.1 ++ w89.1 ++ w80.1 ++ w71.1 ++ w62.1 ++ w53.1 ++ w44.1 ++ w35.1 ++ w26.1 ++ w17.1 ++ w8.1), (w143.2.1 ++ w134.2.1 ++ w125.2.1 ++ w116.2.1 ++ w107.2.1 ++ w98.2.1 ++ w89.2.1 ++ w80.2.1 ++ w71.2.1 ++ w62.2.1 ++ w53.2.1 ++ w44.2.1 ++ w35.2.1 ++ w26.2.1 ++ w17.2.1 ++ w8.2.1), (w143.2.2 ++ w134.2.2 ++ w125.2.2 ++ w116.2.2 ++ w107.2.2 ++ w98.2.2 ++ w89.2.2 ++ w80.2.2 ++ w71.2.2 ++ w62.2.2 ++ w53.2.2 ++ w44.2.2 ++ w35.2.2 ++ w26.2.2 ++ w17.2.2 ++ w8.2.2))

def ph_tile := link_ph_tile ph_bin

def link_photon_frames
    (ph_history : BitVec 32 → BitVec 1 → BitVec 1 → BitVec 4 → BitVec 4 → BitVec 32 × BitVec 32)
    (ph_ring : BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 2 → BitVec 2 → BitVec 2 → BitVec 8 → BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 2 × BitVec 2 × BitVec 2 × BitVec 8)
    (ph_tile : BitVec 272 → BitVec 272 → BitVec 272 → BitVec 2 → BitVec 2 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 16 → BitVec 1 → BitVec 272 × BitVec 272 × BitVec 272)
    (ph_format : BitVec 8 → BitVec 28 → BitVec 17 → BitVec 16 → BitVec 32)
    (ph_crc : BitVec 16 → BitVec 32 → BitVec 16)
    (s : State) (i : Inputs) : State × Pins :=
  let w0 : BitVec 1 := BitVec.ofBool (s.wr_q == (3 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool ((i.rst != 0) || (w0 != 0))
  let w2 : BitVec 1 := BitVec.ofBool (s.rd_q == (3 : BitVec 2))
  let w3 : BitVec 1 := BitVec.ofBool ((w1 != 0) || (w2 != 0))
  let w4 : BitVec 1 := BitVec.ofBool (s.count_q == (3 : BitVec 2))
  let w5 : BitVec 1 := BitVec.ofBool ((w3 != 0) || (w4 != 0))
  let w6 : BitVec 1 := BitVec.ofBool (decide (s.pos_q > (129 : BitVec 8)))
  let w7 : BitVec 1 := BitVec.ofBool ((w5 != 0) || (w6 != 0))
  let w8 : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 2 × BitVec 2 × BitVec 2 × BitVec 8 := ph_ring i.rst i.in_valid i.cut i.out_ready s.wr_q s.rd_q s.count_q s.pos_q
  let w9 : BitVec 32 × BitVec 32 := ph_history s.hist_q i.v0 i.v1 i.m0 i.m1
  let w10 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 0 272 s.a_q) (BitVec.extractLsb' 0 272 s.b_q) (BitVec.extractLsb' 0 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 0 4 s.hist_q) (BitVec.extractLsb' 0 4 w9.1) s.pairs_q (BitVec.extractLsb' 0 1 s.lags_q)
  let w11 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 272 272 s.a_q) (BitVec.extractLsb' 272 272 s.b_q) (BitVec.extractLsb' 272 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 4 4 s.hist_q) (BitVec.extractLsb' 4 4 w9.1) s.pairs_q (BitVec.extractLsb' 1 1 s.lags_q)
  let w12 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 544 272 s.a_q) (BitVec.extractLsb' 544 272 s.b_q) (BitVec.extractLsb' 544 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 8 4 s.hist_q) (BitVec.extractLsb' 8 4 w9.1) s.pairs_q (BitVec.extractLsb' 2 1 s.lags_q)
  let w13 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 816 272 s.a_q) (BitVec.extractLsb' 816 272 s.b_q) (BitVec.extractLsb' 816 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 12 4 s.hist_q) (BitVec.extractLsb' 12 4 w9.1) s.pairs_q (BitVec.extractLsb' 3 1 s.lags_q)
  let w14 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 1088 272 s.a_q) (BitVec.extractLsb' 1088 272 s.b_q) (BitVec.extractLsb' 1088 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 16 4 s.hist_q) (BitVec.extractLsb' 16 4 w9.1) s.pairs_q (BitVec.extractLsb' 4 1 s.lags_q)
  let w15 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 1360 272 s.a_q) (BitVec.extractLsb' 1360 272 s.b_q) (BitVec.extractLsb' 1360 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 20 4 s.hist_q) (BitVec.extractLsb' 20 4 w9.1) s.pairs_q (BitVec.extractLsb' 5 1 s.lags_q)
  let w16 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 1632 272 s.a_q) (BitVec.extractLsb' 1632 272 s.b_q) (BitVec.extractLsb' 1632 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 24 4 s.hist_q) (BitVec.extractLsb' 24 4 w9.1) s.pairs_q (BitVec.extractLsb' 6 1 s.lags_q)
  let w17 : BitVec 272 × BitVec 272 × BitVec 272 := ph_tile (BitVec.extractLsb' 1904 272 s.a_q) (BitVec.extractLsb' 1904 272 s.b_q) (BitVec.extractLsb' 1904 272 s.c_q) s.wr_q w8.2.2.2.2.2.1 w8.2.2.1 w8.2.2.2.1 i.v0 i.v1 i.m0 i.m1 (BitVec.extractLsb' 28 4 s.hist_q) (BitVec.extractLsb' 28 4 w9.1) s.pairs_q (BitVec.extractLsb' 7 1 s.lags_q)
  let w18 : BitVec 2176 := if w7 = 1 then (0 : BitVec 2176) else (w17.1 ++ w16.1 ++ w15.1 ++ w14.1 ++ w13.1 ++ w12.1 ++ w11.1 ++ w10.1)
  let w19 : BitVec 2176 := if w7 = 1 then (0 : BitVec 2176) else (w17.2.1 ++ w16.2.1 ++ w15.2.1 ++ w14.2.1 ++ w13.2.1 ++ w12.2.1 ++ w11.2.1 ++ w10.2.1)
  let w20 : BitVec 2176 := if w7 = 1 then (0 : BitVec 2176) else (w17.2.2 ++ w16.2.2 ++ w15.2.2 ++ w14.2.2 ++ w13.2.2 ++ w12.2.2 ++ w11.2.2 ++ w10.2.2)
  let w21 : BitVec 1 := BitVec.ofBool ((w8.2.1 != 0) && (i.out_ready != 0))
  let w22 : BitVec 1 := BitVec.ofBool (s.rd_q == (1 : BitVec 2))
  let w23 : BitVec 1 := BitVec.ofBool (s.rd_q == (2 : BitVec 2))
  let w24 : BitVec 28 := if w23 = 1 then s.meta2_q else s.meta0_q
  let w25 : BitVec 28 := if w22 = 1 then s.meta1_q else w24
  let w26 : BitVec 7 := (BitVec.extractLsb' 0 7 s.pos_q) - (1 : BitVec 7)
  let w27 : BitVec 1 := BitVec.ofBool (s.rd_q == (1 : BitVec 2))
  let w28 : BitVec 1 := BitVec.ofBool (s.rd_q == (2 : BitVec 2))
  let w29 : BitVec 2176 := if w28 = 1 then s.c_q else s.a_q
  let w30 : BitVec 2176 := if w27 = 1 then s.b_q else w29
  let w31 : BitVec 1088 := if (BitVec.extractLsb' 6 1 w26) = 1 then (BitVec.extractLsb' 1088 1088 w30) else (BitVec.extractLsb' 0 1088 w30)
  let w32 : BitVec 544 := if (BitVec.extractLsb' 5 1 w26) = 1 then (BitVec.extractLsb' 544 544 w31) else (BitVec.extractLsb' 0 544 w31)
  let w33 : BitVec 272 := if (BitVec.extractLsb' 4 1 w26) = 1 then (BitVec.extractLsb' 272 272 w32) else (BitVec.extractLsb' 0 272 w32)
  let w34 : BitVec 136 := if (BitVec.extractLsb' 3 1 w26) = 1 then (BitVec.extractLsb' 136 136 w33) else (BitVec.extractLsb' 0 136 w33)
  let w35 : BitVec 68 := if (BitVec.extractLsb' 2 1 w26) = 1 then (BitVec.extractLsb' 68 68 w34) else (BitVec.extractLsb' 0 68 w34)
  let w36 : BitVec 34 := if (BitVec.extractLsb' 1 1 w26) = 1 then (BitVec.extractLsb' 34 34 w35) else (BitVec.extractLsb' 0 34 w35)
  let w37 : BitVec 17 := if (BitVec.extractLsb' 0 1 w26) = 1 then (BitVec.extractLsb' 17 17 w36) else (BitVec.extractLsb' 0 17 w36)
  let w38 : BitVec 32 := ph_format s.pos_q w25 w37 s.crc_q
  let w39 : BitVec 16 := ph_crc s.crc_q w38
  let w40 : BitVec 16 := if w21 = 1 then w39 else s.crc_q
  let w41 : BitVec 16 := if w8.2.2.2.2.1 = 1 then (65535 : BitVec 16) else w40
  let w42 : BitVec 16 := if w7 = 1 then (65535 : BitVec 16) else w41
  let w43 : BitVec 12 := s.epoch_q + (1 : BitVec 12)
  let w44 : BitVec 12 := if w8.2.2.2.1 = 1 then w43 else s.epoch_q
  let w45 : BitVec 12 := if w7 = 1 then (0 : BitVec 12) else w44
  let w46 : BitVec 17 := ((0 : BitVec 1) ++ s.ticks_q) + ((0 : BitVec 16) ++ i.v0)
  let w47 : BitVec 17 := w46 + ((0 : BitVec 16) ++ i.v1)
  let w48 : BitVec 16 := if (BitVec.extractLsb' 16 1 w47) = 1 then (65535 : BitVec 16) else (BitVec.extractLsb' 0 16 w47)
  let w49 : BitVec 16 := if w8.2.2.1 = 1 then w48 else s.ticks_q
  let w50 : BitVec 16 := if w8.2.2.2.1 = 1 then (0 : BitVec 16) else w49
  let w51 : BitVec 16 := if w7 = 1 then (0 : BitVec 16) else w50
  let w52 : BitVec 16 := if w8.2.2.2.1 = 1 then i.next_pairs else s.pairs_q
  let w53 : BitVec 16 := if w7 = 1 then (65535 : BitVec 16) else w52
  let w54 : BitVec 8 := if w8.2.2.2.1 = 1 then i.next_lags else s.lags_q
  let w55 : BitVec 8 := if w7 = 1 then (255 : BitVec 8) else w54
  let w56 : BitVec 32 := if w8.2.2.1 = 1 then w9.2 else s.hist_q
  let w57 : BitVec 32 := if w8.2.2.2.1 = 1 then (0 : BitVec 32) else w56
  let w58 : BitVec 32 := if w7 = 1 then (0 : BitVec 32) else w57
  let w59 : BitVec 1 := BitVec.ofBool (s.wr_q == (0 : BitVec 2))
  let w60 : BitVec 1 := BitVec.ofBool ((w8.2.2.2.1 != 0) && (w59 != 0))
  let w61 : BitVec 28 := if w60 = 1 then (s.epoch_q ++ w48) else s.meta0_q
  let w62 : BitVec 28 := if w7 = 1 then (0 : BitVec 28) else w61
  let w63 : BitVec 1 := BitVec.ofBool (s.wr_q == (1 : BitVec 2))
  let w64 : BitVec 1 := BitVec.ofBool ((w8.2.2.2.1 != 0) && (w63 != 0))
  let w65 : BitVec 28 := if w64 = 1 then (s.epoch_q ++ w48) else s.meta1_q
  let w66 : BitVec 28 := if w7 = 1 then (0 : BitVec 28) else w65
  let w67 : BitVec 1 := BitVec.ofBool (s.wr_q == (2 : BitVec 2))
  let w68 : BitVec 1 := BitVec.ofBool ((w8.2.2.2.1 != 0) && (w67 != 0))
  let w69 : BitVec 28 := if w68 = 1 then (s.epoch_q ++ w48) else s.meta2_q
  let w70 : BitVec 28 := if w7 = 1 then (0 : BitVec 28) else w69
  let w71 : BitVec 32 := if w8.2.1 = 1 then w38 else (0 : BitVec 32)
  ({a_q := w18, b_q := w19, c_q := w20, wr_q := w8.2.2.2.2.2.1, rd_q := w8.2.2.2.2.2.2.1, count_q := w8.2.2.2.2.2.2.2.1, pos_q := w8.2.2.2.2.2.2.2.2, crc_q := w42, epoch_q := w45, ticks_q := w51, pairs_q := w53, lags_q := w55, hist_q := w58, meta0_q := w62, meta1_q := w66, meta2_q := w70}, {in_ready := w8.1, out_valid := w8.2.1, out_word := w71})

def photon_frames := link_photon_frames ph_history ph_ring ph_tile ph_format ph_crc

end Photon.Net
