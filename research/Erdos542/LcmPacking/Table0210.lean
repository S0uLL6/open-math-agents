module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight210 (a : ℕ) : ℕ :=
  (if a ≤ 108 then
  (if a ≤ 54 then
    (if a ≤ 27 then
      0 else
      (if a ≤ 41 then
        0 else
        (if a ≤ 48 then
          (if a ≤ 45 then (if a ≤ 43 then (if a ≤ 42 then 0 else 3876) else 0) else (if a ≤ 47 then (if a ≤ 46 then 3210 else 3547) else 0)) else
          (if a ≤ 51 then (if a ≤ 50 then 0 else 9125) else (if a ≤ 53 then (if a ≤ 52 then 0 else 3145) else 0))))) else
    (if a ≤ 81 then
      (if a ≤ 68 then
        (if a ≤ 61 then
          (if a ≤ 58 then (if a ≤ 56 then 0 else (if a ≤ 57 then 2924 else 2546)) else (if a ≤ 60 then (if a ≤ 59 then 2825 else 0) else 2733)) else
          (if a ≤ 65 then (if a ≤ 63 then (if a ≤ 62 then 6990 else 2646) else (if a ≤ 64 then 0 else 2565)) else (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else 0))) else
        (if a ≤ 75 then
          (if a ≤ 72 then (if a ≤ 70 then 0 else (if a ≤ 71 then 7043 else 3473)) else (if a ≤ 74 then (if a ≤ 73 then 6850 else 6757) else 0)) else
          (if a ≤ 78 then (if a ≤ 77 then (if a ≤ 76 then 6579 else 6494) else 0) else (if a ≤ 80 then (if a ≤ 79 then 6330 else 0) else 3087)))) else
      (if a ≤ 95 then
        (if a ≤ 88 then
          (if a ≤ 85 then (if a ≤ 83 then (if a ≤ 82 then 6098 else 6025) else 0) else (if a ≤ 87 then (if a ≤ 86 then 5814 else 5419) else 5935)) else
          (if a ≤ 92 then (if a ≤ 90 then (if a ≤ 89 then 5618 else 3703) else (if a ≤ 91 then 2656 else 5435)) else (if a ≤ 94 then (if a ≤ 93 then 0 else 5320) else 5264))) else
        (if a ≤ 102 then
          (if a ≤ 99 then (if a ≤ 97 then (if a ≤ 96 then 2605 else 5155) else 0) else (if a ≤ 101 then (if a ≤ 100 then 0 else 4951) else 0)) else
          (if a ≤ 105 then (if a ≤ 104 then (if a ≤ 103 then 4855 else 0) else 4876) else (if a ≤ 107 then (if a ≤ 106 then 9434 else 9346) else 9260)))))) else
  (if a ≤ 163 then
    (if a ≤ 136 then
      (if a ≤ 122 then
        (if a ≤ 115 then
          (if a ≤ 112 then (if a ≤ 110 then (if a ≤ 109 then 9175 else 9091) else (if a ≤ 111 then 9010 else 8929)) else (if a ≤ 114 then (if a ≤ 113 then 8850 else 8772) else 8696)) else
          (if a ≤ 119 then (if a ≤ 117 then (if a ≤ 116 then 8621 else 8548) else (if a ≤ 118 then 8475 else 8404)) else (if a ≤ 121 then (if a ≤ 120 then 8334 else 8265) else 8197))) else
        (if a ≤ 129 then
          (if a ≤ 126 then (if a ≤ 124 then (if a ≤ 123 then 8131 else 8065) else (if a ≤ 125 then 8000 else 7937)) else (if a ≤ 128 then (if a ≤ 127 then 7875 else 7813) else 7752)) else
          (if a ≤ 133 then (if a ≤ 131 then (if a ≤ 130 then 7693 else 7634) else (if a ≤ 132 then 11112 else 7519)) else (if a ≤ 135 then (if a ≤ 134 then 7463 else 10142) else 7353)))) else
      (if a ≤ 150 then
        (if a ≤ 143 then
          (if a ≤ 140 then (if a ≤ 138 then (if a ≤ 137 then 7300 else 9662) else (if a ≤ 139 then 7195 else 10268)) else (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else 6994)) else
          (if a ≤ 147 then (if a ≤ 145 then (if a ≤ 144 then 10417 else 6897) else (if a ≤ 146 then 6850 else 10205)) else (if a ≤ 149 then (if a ≤ 148 then 6757 else 6712) else 13334))) else
        (if a ≤ 157 then
          (if a ≤ 154 then (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else (if a ≤ 153 then 6536 else 6494)) else (if a ≤ 156 then (if a ≤ 155 then 6452 else 12821) else 6370)) else
          (if a ≤ 160 then (if a ≤ 159 then (if a ≤ 158 then 6330 else 6290) else 13021) else (if a ≤ 162 then (if a ≤ 161 then 6212 else 9260) else 6135))))) else
    (if a ≤ 190 then
      (if a ≤ 177 then
        (if a ≤ 170 then
          (if a ≤ 167 then (if a ≤ 165 then (if a ≤ 164 then 6098 else 9091) else (if a ≤ 166 then 6025 else 5989)) else (if a ≤ 169 then (if a ≤ 168 then 11905 else 5918) else 12255)) else
          (if a ≤ 174 then (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else (if a ≤ 173 then 5781 else 6076)) else (if a ≤ 176 then (if a ≤ 175 then 8667 else 5682) else 5650))) else
        (if a ≤ 184 then
          (if a ≤ 181 then (if a ≤ 179 then (if a ≤ 178 then 5618 else 5587) else (if a ≤ 180 then 8379 else 5525)) else (if a ≤ 183 then (if a ≤ 182 then 8334 else 5465) else 5435)) else
          (if a ≤ 187 then (if a ≤ 186 then (if a ≤ 185 then 5406 else 10753) else 5348) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 5292) else 5264)))) else
      (if a ≤ 204 then
        (if a ≤ 197 then
          (if a ≤ 194 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 7813) else (if a ≤ 193 then 5182 else 5155)) else (if a ≤ 196 then (if a ≤ 195 then 5129 else 10205) else 5077)) else
          (if a ≤ 201 then (if a ≤ 199 then (if a ≤ 198 then 10102 else 5026) else (if a ≤ 200 then 10000 else 4976)) else (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 9804))) else
        (if a ≤ 211 then
          (if a ≤ 208 then (if a ≤ 206 then (if a ≤ 205 then 4879 else 4855) else (if a ≤ 207 then 4831 else 9616)) else (if a ≤ 210 then (if a ≤ 209 then 4785 else 4762) else 4740)) else
          (if a ≤ 214 then (if a ≤ 213 then (if a ≤ 212 then 4717 else 4695) else 4673) else (if a ≤ 216 then (if a ≤ 215 then 4652 else 4630) else 4609)))))))

private theorem cert210 : BlockCertificate 210 217 1000000 weight210 := by decide +kernel

theorem window_210_217 : CheckedRange 210 217 := checked_range_of_weights weight210 cert210

end Erdos542Packing
