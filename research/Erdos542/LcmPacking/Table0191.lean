module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight191 (a : ℕ) : ℕ :=
  (if a ≤ 98 then
  (if a ≤ 49 then
    (if a ≤ 24 then
      (if a ≤ 12 then
        0 else
        (if a ≤ 18 then
          0 else
          (if a ≤ 21 then (if a ≤ 20 then (if a ≤ 19 then 3885 else 0) else 0) else (if a ≤ 23 then (if a ≤ 22 then 0 else 3210) else 0)))) else
      (if a ≤ 37 then
        0 else
        (if a ≤ 43 then
          (if a ≤ 40 then 0 else (if a ≤ 42 then (if a ≤ 41 then 4066 else 0) else 3876)) else
          (if a ≤ 46 then (if a ≤ 45 then (if a ≤ 44 then 0 else 971) else 0) else (if a ≤ 48 then (if a ≤ 47 then 3547 else 0) else 0))))) else
    (if a ≤ 74 then
      (if a ≤ 62 then
        (if a ≤ 56 then
          (if a ≤ 53 then (if a ≤ 51 then (if a ≤ 50 then 0 else 3268) else (if a ≤ 52 then 0 else 3145)) else 0) else
          (if a ≤ 59 then (if a ≤ 58 then (if a ≤ 57 then 2924 else 7472) else 2825) else (if a ≤ 61 then (if a ≤ 60 then 0 else 2733) else 6990))) else
        (if a ≤ 68 then
          (if a ≤ 65 then (if a ≤ 64 then (if a ≤ 63 then 0 else 7813) else 7693) else (if a ≤ 67 then (if a ≤ 66 then 0 else 7463) else 7353)) else
          (if a ≤ 71 then (if a ≤ 70 then (if a ≤ 69 then 0 else 728) else 7043) else (if a ≤ 73 then (if a ≤ 72 then 3473 else 6850) else 6757)))) else
      (if a ≤ 86 then
        (if a ≤ 80 then
          (if a ≤ 77 then (if a ≤ 76 then (if a ≤ 75 then 0 else 6579) else 3139) else (if a ≤ 79 then (if a ≤ 78 then 7479 else 6330) else 9206)) else
          (if a ≤ 83 then (if a ≤ 82 then (if a ≤ 81 then 0 else 6098) else 6025) else (if a ≤ 85 then (if a ≤ 84 then 0 else 5883) else 5814))) else
        (if a ≤ 92 then
          (if a ≤ 89 then (if a ≤ 88 then (if a ≤ 87 then 5748 else 0) else 5618) else (if a ≤ 91 then (if a ≤ 90 then 0 else 5495) else 5435)) else
          (if a ≤ 95 then (if a ≤ 94 then (if a ≤ 93 then 0 else 5320) else 5264) else (if a ≤ 97 then (if a ≤ 96 then 10417 else 10310) else 11414)))))) else
  (if a ≤ 147 then
    (if a ≤ 123 then
      (if a ≤ 111 then
        (if a ≤ 105 then
          (if a ≤ 102 then (if a ≤ 100 then (if a ≤ 99 then 10102 else 10000) else (if a ≤ 101 then 9901 else 9804)) else (if a ≤ 104 then (if a ≤ 103 then 9709 else 9616) else 9524)) else
          (if a ≤ 108 then (if a ≤ 107 then (if a ≤ 106 then 9434 else 9346) else 9260) else (if a ≤ 110 then (if a ≤ 109 then 9175 else 9091) else 9010))) else
        (if a ≤ 117 then
          (if a ≤ 114 then (if a ≤ 113 then (if a ≤ 112 then 8929 else 8850) else 8772) else (if a ≤ 116 then (if a ≤ 115 then 8696 else 8621) else 8548)) else
          (if a ≤ 120 then (if a ≤ 119 then (if a ≤ 118 then 8475 else 8404) else 9545) else (if a ≤ 122 then (if a ≤ 121 then 8265 else 8197) else 8131)))) else
      (if a ≤ 135 then
        (if a ≤ 129 then
          (if a ≤ 126 then (if a ≤ 125 then (if a ≤ 124 then 8065 else 8000) else 10583) else (if a ≤ 128 then (if a ≤ 127 then 7875 else 7813) else 7752)) else
          (if a ≤ 132 then (if a ≤ 131 then (if a ≤ 130 then 7693 else 7634) else 15152) else (if a ≤ 134 then (if a ≤ 133 then 7519 else 7463) else 10142))) else
        (if a ≤ 141 then
          (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else 14493) else (if a ≤ 140 then (if a ≤ 139 then 7195 else 13559) else 7093)) else
          (if a ≤ 144 then (if a ≤ 143 then (if a ≤ 142 then 7043 else 6994) else 10417) else (if a ≤ 146 then (if a ≤ 145 then 6897 else 6850) else 8995))))) else
    (if a ≤ 172 then
      (if a ≤ 160 then
        (if a ≤ 154 then
          (if a ≤ 151 then (if a ≤ 149 then (if a ≤ 148 then 6757 else 6712) else (if a ≤ 150 then 16286 else 6623)) else (if a ≤ 153 then (if a ≤ 152 then 6579 else 6536) else 9849)) else
          (if a ≤ 157 then (if a ≤ 156 then (if a ≤ 155 then 6452 else 9616) else 6370) else (if a ≤ 159 then (if a ≤ 158 then 6330 else 6290) else 6250))) else
        (if a ≤ 166 then
          (if a ≤ 163 then (if a ≤ 162 then (if a ≤ 161 then 6212 else 12346) else 6135) else (if a ≤ 165 then (if a ≤ 164 then 6098 else 9091) else 6025)) else
          (if a ≤ 169 then (if a ≤ 168 then (if a ≤ 167 then 5989 else 13228) else 5918) else (if a ≤ 171 then (if a ≤ 170 then 5883 else 5848) else 5814)))) else
      (if a ≤ 184 then
        (if a ≤ 178 then
          (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 5781 else 5748) else 5715) else (if a ≤ 177 then (if a ≤ 176 then 11364 else 5650) else 5618)) else
          (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 11112) else 5525) else (if a ≤ 183 then (if a ≤ 182 then 5495 else 5465) else 5435))) else
        (if a ≤ 190 then
          (if a ≤ 187 then (if a ≤ 186 then (if a ≤ 185 then 5406 else 10753) else 5348) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 5292) else 5264)) else
          (if a ≤ 193 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 5209) else 5182) else (if a ≤ 195 then (if a ≤ 194 then 5155 else 5129) else 5103)))))))

private theorem cert191 : BlockCertificate 191 196 1000000 weight191 := by decide +kernel

theorem window_191_196 : CheckedRange 191 196 := checked_range_of_weights weight191 cert191

end Erdos542Packing
