module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight197 (a : ℕ) : ℕ :=
  (if a ≤ 101 then
  (if a ≤ 50 then
    (if a ≤ 25 then
      (if a ≤ 12 then
        0 else
        (if a ≤ 19 then
          (if a ≤ 16 then 0 else (if a ≤ 18 then 0 else 3885)) else
          (if a ≤ 22 then 0 else (if a ≤ 24 then 0 else 888)))) else
      (if a ≤ 38 then
        0 else
        (if a ≤ 44 then
          (if a ≤ 41 then (if a ≤ 40 then 0 else 4066) else (if a ≤ 43 then (if a ≤ 42 then 0 else 3876) else 0)) else
          (if a ≤ 47 then (if a ≤ 46 then 0 else 3547) else 0)))) else
    (if a ≤ 76 then
      (if a ≤ 63 then
        (if a ≤ 57 then
          (if a ≤ 54 then (if a ≤ 52 then (if a ≤ 51 then 3268 else 0) else (if a ≤ 53 then 3145 else 0)) else (if a ≤ 56 then (if a ≤ 55 then 3031 else 0) else 2924)) else
          (if a ≤ 60 then (if a ≤ 59 then (if a ≤ 58 then 7472 else 2825) else 0) else (if a ≤ 62 then (if a ≤ 61 then 2733 else 0) else 0))) else
        (if a ≤ 70 then
          (if a ≤ 67 then (if a ≤ 65 then (if a ≤ 64 then 0 else 2565) else (if a ≤ 66 then 0 else 7463)) else (if a ≤ 69 then (if a ≤ 68 then 7353 else 6833) else 0)) else
          (if a ≤ 73 then (if a ≤ 72 then (if a ≤ 71 then 7043 else 0) else 6850) else (if a ≤ 75 then (if a ≤ 74 then 6757 else 0) else 6579)))) else
      (if a ≤ 89 then
        (if a ≤ 83 then
          (if a ≤ 80 then (if a ≤ 78 then (if a ≤ 77 then 3139 else 3206) else (if a ≤ 79 then 6330 else 3646)) else (if a ≤ 82 then (if a ≤ 81 then 0 else 6098) else 6025)) else
          (if a ≤ 86 then (if a ≤ 85 then (if a ≤ 84 then 2877 else 5883) else 5814) else (if a ≤ 88 then 0 else 5618))) else
        (if a ≤ 95 then
          (if a ≤ 92 then (if a ≤ 91 then (if a ≤ 90 then 0 else 2656) else 5435) else (if a ≤ 94 then (if a ≤ 93 then 0 else 5320) else 5264)) else
          (if a ≤ 98 then (if a ≤ 97 then (if a ≤ 96 then 0 else 5155) else 6312) else (if a ≤ 100 then (if a ≤ 99 then 10102 else 10000) else 9901)))))) else
  (if a ≤ 152 then
    (if a ≤ 127 then
      (if a ≤ 114 then
        (if a ≤ 108 then
          (if a ≤ 105 then (if a ≤ 103 then (if a ≤ 102 then 9804 else 9709) else (if a ≤ 104 then 9616 else 9524)) else (if a ≤ 107 then (if a ≤ 106 then 9434 else 9346) else 9260)) else
          (if a ≤ 111 then (if a ≤ 110 then (if a ≤ 109 then 9175 else 9091) else 9010) else (if a ≤ 113 then (if a ≤ 112 then 8929 else 8850) else 8772))) else
        (if a ≤ 121 then
          (if a ≤ 118 then (if a ≤ 116 then (if a ≤ 115 then 8696 else 8621) else (if a ≤ 117 then 8548 else 8475)) else (if a ≤ 120 then (if a ≤ 119 then 8404 else 8334) else 8265)) else
          (if a ≤ 124 then (if a ≤ 123 then (if a ≤ 122 then 8197 else 8131) else 8065) else (if a ≤ 126 then (if a ≤ 125 then 8000 else 11905) else 7875)))) else
      (if a ≤ 140 then
        (if a ≤ 134 then
          (if a ≤ 131 then (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else (if a ≤ 130 then 7693 else 7634)) else (if a ≤ 133 then (if a ≤ 132 then 15152 else 7519) else 7463)) else
          (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 10142 else 7353) else 7300) else (if a ≤ 139 then (if a ≤ 138 then 10870 else 7195) else 14286))) else
        (if a ≤ 146 then
          (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else 6994) else (if a ≤ 145 then (if a ≤ 144 then 13889 else 6897) else 6850)) else
          (if a ≤ 149 then (if a ≤ 148 then (if a ≤ 147 then 8995 else 6757) else 6712) else (if a ≤ 151 then (if a ≤ 150 then 15399 else 6623) else 6579))))) else
    (if a ≤ 177 then
      (if a ≤ 165 then
        (if a ≤ 159 then
          (if a ≤ 156 then (if a ≤ 154 then (if a ≤ 153 then 6536 else 9849) else (if a ≤ 155 then 6452 else 9616)) else (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else 6290)) else
          (if a ≤ 162 then (if a ≤ 161 then (if a ≤ 160 then 13021 else 6212) else 12346) else (if a ≤ 164 then (if a ≤ 163 then 6135 else 6098) else 6061))) else
        (if a ≤ 171 then
          (if a ≤ 168 then (if a ≤ 167 then (if a ≤ 166 then 6025 else 5989) else 9028) else (if a ≤ 170 then (if a ≤ 169 then 5918 else 5883) else 5848)) else
          (if a ≤ 174 then (if a ≤ 173 then (if a ≤ 172 then 5814 else 5781) else 11495) else (if a ≤ 176 then (if a ≤ 175 then 5715 else 11364) else 5650)))) else
      (if a ≤ 190 then
        (if a ≤ 184 then
          (if a ≤ 181 then (if a ≤ 179 then (if a ≤ 178 then 5618 else 5587) else (if a ≤ 180 then 12082 else 5525)) else (if a ≤ 183 then (if a ≤ 182 then 8334 else 5465) else 5435)) else
          (if a ≤ 187 then (if a ≤ 186 then (if a ≤ 185 then 5406 else 17742) else 5348) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 5292) else 5264))) else
        (if a ≤ 196 then
          (if a ≤ 193 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 10417) else 5182) else (if a ≤ 195 then (if a ≤ 194 then 5155 else 5129) else 5103)) else
          (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 5077 else 5051) else 5026) else (if a ≤ 201 then (if a ≤ 200 then 5000 else 4976) else 4951)))))))

private theorem cert197 : BlockCertificate 197 202 1000000 weight197 := by decide +kernel

theorem window_197_202 : CheckedRange 197 202 := checked_range_of_weights weight197 cert197

end Erdos542Packing
