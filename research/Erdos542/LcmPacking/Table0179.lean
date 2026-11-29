module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight179 (a : ℕ) : ℕ :=
  (if a ≤ 92 then
  (if a ≤ 46 then
    (if a ≤ 23 then
      (if a ≤ 11 then
        0 else
        (if a ≤ 17 then
          (if a ≤ 14 then 0 else (if a ≤ 16 then 0 else 4342)) else
          0)) else
      (if a ≤ 35 then
        (if a ≤ 29 then
          (if a ≤ 26 then (if a ≤ 25 then (if a ≤ 24 then 0 else 2953) else 0) else (if a ≤ 28 then (if a ≤ 27 then 0 else 482) else 0)) else
          0) else
        (if a ≤ 41 then
          (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 0 else 4505) else 0) else (if a ≤ 40 then 0 else 4066)) else
          (if a ≤ 44 then (if a ≤ 43 then (if a ≤ 42 then 0 else 3876) else 0) else 0)))) else
    (if a ≤ 69 then
      (if a ≤ 58 then
        (if a ≤ 52 then
          (if a ≤ 49 then (if a ≤ 48 then (if a ≤ 47 then 3547 else 0) else 0) else (if a ≤ 51 then (if a ≤ 50 then 0 else 3268) else 0)) else
          (if a ≤ 55 then (if a ≤ 54 then (if a ≤ 53 then 3145 else 0) else 0) else (if a ≤ 57 then (if a ≤ 56 then 0 else 2423) else 0))) else
        (if a ≤ 64 then
          (if a ≤ 61 then (if a ≤ 60 then (if a ≤ 59 then 2825 else 0) else 8197) else (if a ≤ 63 then (if a ≤ 62 then 8065 else 0) else 7813)) else
          (if a ≤ 67 then (if a ≤ 66 then (if a ≤ 65 then 0 else 3788) else 7463) else (if a ≤ 68 then 7353 else 0)))) else
      (if a ≤ 81 then
        (if a ≤ 75 then
          (if a ≤ 72 then (if a ≤ 71 then (if a ≤ 70 then 0 else 7043) else 0) else (if a ≤ 74 then (if a ≤ 73 then 6850 else 6757) else 3334)) else
          (if a ≤ 78 then (if a ≤ 77 then (if a ≤ 76 then 6579 else 0) else 0) else (if a ≤ 80 then (if a ≤ 79 then 6330 else 6250) else 0))) else
        (if a ≤ 87 then
          (if a ≤ 84 then (if a ≤ 83 then (if a ≤ 82 then 6098 else 6025) else 0) else (if a ≤ 86 then (if a ≤ 85 then 5883 else 5814) else 0)) else
          (if a ≤ 90 then (if a ≤ 89 then (if a ≤ 88 then 5682 else 5618) else 11112) else (if a ≤ 91 then 10990 else 10870)))))) else
  (if a ≤ 138 then
    (if a ≤ 115 then
      (if a ≤ 104 then
        (if a ≤ 98 then
          (if a ≤ 95 then (if a ≤ 94 then (if a ≤ 93 then 10753 else 10639) else 10527) else (if a ≤ 97 then (if a ≤ 96 then 10417 else 10310) else 10205)) else
          (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 10102 else 10000) else 9901) else (if a ≤ 103 then (if a ≤ 102 then 9804 else 9709) else 9616))) else
        (if a ≤ 110 then
          (if a ≤ 107 then (if a ≤ 106 then (if a ≤ 105 then 9524 else 9434) else 9346) else (if a ≤ 109 then (if a ≤ 108 then 13581 else 9175) else 9091)) else
          (if a ≤ 113 then (if a ≤ 112 then (if a ≤ 111 then 9010 else 8929) else 8850) else (if a ≤ 114 then 13158 else 8696)))) else
      (if a ≤ 127 then
        (if a ≤ 121 then
          (if a ≤ 118 then (if a ≤ 117 then (if a ≤ 116 then 8621 else 8548) else 8475) else (if a ≤ 120 then (if a ≤ 119 then 8404 else 16667) else 8265)) else
          (if a ≤ 124 then (if a ≤ 123 then (if a ≤ 122 then 8197 else 8131) else 8065) else (if a ≤ 126 then (if a ≤ 125 then 8000 else 15874) else 7875))) else
        (if a ≤ 133 then
          (if a ≤ 130 then (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else 15385) else (if a ≤ 132 then (if a ≤ 131 then 7634 else 11364) else 7519)) else
          (if a ≤ 136 then (if a ≤ 135 then (if a ≤ 134 then 7463 else 11112) else 7353) else (if a ≤ 137 then 7300 else 17702))))) else
    (if a ≤ 161 then
      (if a ≤ 150 then
        (if a ≤ 144 then
          (if a ≤ 141 then (if a ≤ 140 then (if a ≤ 139 then 7195 else 14286) else 7093) else (if a ≤ 143 then (if a ≤ 142 then 7043 else 6994) else 14198)) else
          (if a ≤ 147 then (if a ≤ 146 then (if a ≤ 145 then 6897 else 6850) else 10205) else (if a ≤ 149 then (if a ≤ 148 then 6757 else 6712) else 10000))) else
        (if a ≤ 156 then
          (if a ≤ 153 then (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else 6536) else (if a ≤ 155 then (if a ≤ 154 then 12988 else 6452) else 17095)) else
          (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else 6290) else (if a ≤ 160 then 6250 else 6212)))) else
      (if a ≤ 173 then
        (if a ≤ 167 then
          (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 12346 else 6135) else 6098) else (if a ≤ 166 then (if a ≤ 165 then 9091 else 6025) else 5989)) else
          (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 12019 else 5918) else 5883) else (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else 5781))) else
        (if a ≤ 179 then
          (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 18966 else 5715) else 5682) else (if a ≤ 178 then (if a ≤ 177 then 5650 else 5618) else 5587)) else
          (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 5556 else 5525) else 5495) else (if a ≤ 183 then 5465 else 5435)))))))

private theorem cert179 : BlockCertificate 179 184 1000000 weight179 := by decide +kernel

theorem window_179_184 : CheckedRange 179 184 := checked_range_of_weights weight179 cert179

end Erdos542Packing
