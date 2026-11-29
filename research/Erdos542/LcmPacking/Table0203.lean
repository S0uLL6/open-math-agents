module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight203 (a : ℕ) : ℕ :=
  (if a ≤ 104 then
  (if a ≤ 52 then
    (if a ≤ 26 then
      (if a ≤ 13 then
        0 else
        (if a ≤ 20 then
          (if a ≤ 17 then 0 else (if a ≤ 19 then (if a ≤ 18 then 0 else 3885) else 0)) else
          0)) else
      (if a ≤ 39 then
        (if a ≤ 33 then
          (if a ≤ 30 then 0 else (if a ≤ 32 then (if a ≤ 31 then 0 else 521) else 0)) else
          0) else
        (if a ≤ 46 then
          (if a ≤ 43 then (if a ≤ 41 then (if a ≤ 40 then 0 else 4066) else (if a ≤ 42 then 0 else 3876)) else (if a ≤ 45 then 0 else 3210)) else
          (if a ≤ 49 then (if a ≤ 48 then (if a ≤ 47 then 3547 else 0) else 0) else (if a ≤ 51 then (if a ≤ 50 then 0 else 3268) else 0))))) else
    (if a ≤ 78 then
      (if a ≤ 65 then
        (if a ≤ 59 then
          (if a ≤ 56 then (if a ≤ 54 then (if a ≤ 53 then 3145 else 0) else 0) else (if a ≤ 58 then (if a ≤ 57 then 2924 else 0) else 2825)) else
          (if a ≤ 62 then (if a ≤ 61 then (if a ≤ 60 then 0 else 2733) else 2689) else 0)) else
        (if a ≤ 72 then
          (if a ≤ 69 then (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else (if a ≤ 68 then 7353 else 6833)) else (if a ≤ 71 then (if a ≤ 70 then 7143 else 7043) else 0)) else
          (if a ≤ 75 then (if a ≤ 74 then (if a ≤ 73 then 6850 else 6757) else 3367) else (if a ≤ 77 then (if a ≤ 76 then 6579 else 4654) else 0)))) else
      (if a ≤ 91 then
        (if a ≤ 85 then
          (if a ≤ 82 then (if a ≤ 80 then (if a ≤ 79 then 6330 else 0) else (if a ≤ 81 then 3087 else 6098)) else (if a ≤ 84 then (if a ≤ 83 then 6025 else 0) else 5883)) else
          (if a ≤ 88 then (if a ≤ 87 then (if a ≤ 86 then 5814 else 5419) else 2932) else (if a ≤ 90 then (if a ≤ 89 then 5618 else 0) else 0))) else
        (if a ≤ 98 then
          (if a ≤ 95 then (if a ≤ 93 then (if a ≤ 92 then 5435 else 9678) else (if a ≤ 94 then 5320 else 5264)) else (if a ≤ 97 then (if a ≤ 96 then 0 else 5155) else 0)) else
          (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 5051 else 5000) else 4951) else (if a ≤ 103 then (if a ≤ 102 then 9804 else 9709) else 9616)))))) else
  (if a ≤ 157 then
    (if a ≤ 131 then
      (if a ≤ 118 then
        (if a ≤ 111 then
          (if a ≤ 108 then (if a ≤ 106 then (if a ≤ 105 then 9524 else 9434) else (if a ≤ 107 then 9346 else 9260)) else (if a ≤ 110 then (if a ≤ 109 then 9175 else 9344) else 9010)) else
          (if a ≤ 115 then (if a ≤ 113 then (if a ≤ 112 then 8929 else 8850) else (if a ≤ 114 then 8772 else 8696)) else (if a ≤ 117 then (if a ≤ 116 then 8621 else 8548) else 8475))) else
        (if a ≤ 125 then
          (if a ≤ 122 then (if a ≤ 120 then (if a ≤ 119 then 8404 else 8334) else (if a ≤ 121 then 8265 else 8197)) else (if a ≤ 124 then (if a ≤ 123 then 8131 else 8065) else 8000)) else
          (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 10583 else 7875) else 7813) else (if a ≤ 130 then (if a ≤ 129 then 7752 else 7693) else 7634)))) else
      (if a ≤ 144 then
        (if a ≤ 138 then
          (if a ≤ 135 then (if a ≤ 133 then (if a ≤ 132 then 11364 else 7519) else (if a ≤ 134 then 7463 else 10142)) else (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else 7661)) else
          (if a ≤ 141 then (if a ≤ 140 then (if a ≤ 139 then 7195 else 7143) else 7093) else (if a ≤ 143 then (if a ≤ 142 then 7043 else 6994) else 13889))) else
        (if a ≤ 151 then
          (if a ≤ 148 then (if a ≤ 146 then (if a ≤ 145 then 6897 else 6850) else (if a ≤ 147 then 10205 else 6757)) else (if a ≤ 150 then (if a ≤ 149 then 6712 else 12919) else 6623)) else
          (if a ≤ 154 then (if a ≤ 153 then (if a ≤ 152 then 6579 else 6536) else 8334) else (if a ≤ 156 then (if a ≤ 155 then 6452 else 12821) else 6370))))) else
    (if a ≤ 183 then
      (if a ≤ 170 then
        (if a ≤ 164 then
          (if a ≤ 161 then (if a ≤ 159 then (if a ≤ 158 then 6330 else 6290) else (if a ≤ 160 then 12500 else 6212)) else (if a ≤ 163 then (if a ≤ 162 then 9260 else 6135) else 6098)) else
          (if a ≤ 167 then (if a ≤ 166 then (if a ≤ 165 then 8839 else 6025) else 5989) else (if a ≤ 169 then (if a ≤ 168 then 13228 else 5918) else 5883))) else
        (if a ≤ 177 then
          (if a ≤ 174 then (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else (if a ≤ 173 then 5781 else 8621)) else (if a ≤ 176 then (if a ≤ 175 then 5715 else 8433) else 5650)) else
          (if a ≤ 180 then (if a ≤ 179 then (if a ≤ 178 then 5618 else 5587) else 12082) else (if a ≤ 182 then (if a ≤ 181 then 5525 else 10990) else 5465)))) else
      (if a ≤ 196 then
        (if a ≤ 190 then
          (if a ≤ 187 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else (if a ≤ 186 then 5377 else 5348)) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 5292) else 5264)) else
          (if a ≤ 193 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 10417) else 5182) else (if a ≤ 195 then (if a ≤ 194 then 5155 else 7693) else 10205))) else
        (if a ≤ 203 then
          (if a ≤ 200 then (if a ≤ 198 then (if a ≤ 197 then 5077 else 5051) else (if a ≤ 199 then 5026 else 5000)) else (if a ≤ 202 then (if a ≤ 201 then 4976 else 4951) else 4927)) else
          (if a ≤ 206 then (if a ≤ 205 then (if a ≤ 204 then 4902 else 4879) else 4855) else (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else 4785)))))))

private theorem cert203 : BlockCertificate 203 209 1000000 weight203 := by decide +kernel

theorem window_203_209 : CheckedRange 203 209 := checked_range_of_weights weight203 cert203

end Erdos542Packing
