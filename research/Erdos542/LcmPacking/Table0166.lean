module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight166 (a : ℕ) : ℕ :=
  (if a ≤ 85 then
  (if a ≤ 42 then
    (if a ≤ 21 then
      0 else
      (if a ≤ 32 then
        (if a ≤ 27 then
          (if a ≤ 24 then (if a ≤ 23 then (if a ≤ 22 then 0 else 3210) else 0) else (if a ≤ 26 then (if a ≤ 25 then 0 else 8301) else 0)) else
          0) else
        (if a ≤ 37 then
          (if a ≤ 35 then (if a ≤ 34 then 0 else 4649) else (if a ≤ 36 then 0 else 4505)) else
          (if a ≤ 40 then (if a ≤ 39 then (if a ≤ 38 then 0 else 4274) else 0) else (if a ≤ 41 then 4066 else 0))))) else
    (if a ≤ 64 then
      (if a ≤ 53 then
        (if a ≤ 48 then
          (if a ≤ 45 then (if a ≤ 44 then (if a ≤ 43 then 3876 else 0) else 0) else (if a ≤ 47 then (if a ≤ 46 then 0 else 3547) else 386)) else
          (if a ≤ 51 then (if a ≤ 50 then (if a ≤ 49 then 0 else 8667) else 2708) else (if a ≤ 52 then 0 else 3145))) else
        (if a ≤ 59 then
          (if a ≤ 56 then (if a ≤ 55 then 0 else 8483) else (if a ≤ 58 then (if a ≤ 57 then 8271 else 8621) else 8475)) else
          (if a ≤ 62 then (if a ≤ 61 then (if a ≤ 60 then 0 else 8197) else 8065) else (if a ≤ 63 then 0 else 7813)))) else
      (if a ≤ 75 then
        (if a ≤ 70 then
          (if a ≤ 67 then (if a ≤ 66 then (if a ≤ 65 then 7660 else 0) else 7463) else (if a ≤ 69 then (if a ≤ 68 then 7353 else 0) else 3453)) else
          (if a ≤ 73 then (if a ≤ 72 then (if a ≤ 71 then 7043 else 0) else 6850) else (if a ≤ 74 then 6757 else 6667))) else
        (if a ≤ 80 then
          (if a ≤ 78 then (if a ≤ 77 then (if a ≤ 76 then 6579 else 0) else 3206) else (if a ≤ 79 then 6330 else 6250)) else
          (if a ≤ 83 then (if a ≤ 82 then (if a ≤ 81 then 0 else 6098) else 6025) else (if a ≤ 84 then 11905 else 11765)))))) else
  (if a ≤ 128 then
    (if a ≤ 107 then
      (if a ≤ 96 then
        (if a ≤ 91 then
          (if a ≤ 88 then (if a ≤ 87 then (if a ≤ 86 then 11628 else 11495) else 11364) else (if a ≤ 90 then (if a ≤ 89 then 11236 else 11112) else 10990)) else
          (if a ≤ 94 then (if a ≤ 93 then (if a ≤ 92 then 10870 else 10753) else 10639) else (if a ≤ 95 then 10527 else 10417))) else
        (if a ≤ 102 then
          (if a ≤ 99 then (if a ≤ 98 then (if a ≤ 97 then 10310 else 10205) else 10102) else (if a ≤ 101 then (if a ≤ 100 then 10000 else 9901) else 14706)) else
          (if a ≤ 105 then (if a ≤ 104 then (if a ≤ 103 then 9709 else 9616) else 9638) else (if a ≤ 106 then 9434 else 9346)))) else
      (if a ≤ 118 then
        (if a ≤ 113 then
          (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 13581 else 9175) else 9091) else (if a ≤ 112 then (if a ≤ 111 then 9010 else 9375) else 8850)) else
          (if a ≤ 116 then (if a ≤ 115 then (if a ≤ 114 then 13158 else 8696) else 8621) else (if a ≤ 117 then 8548 else 8475))) else
        (if a ≤ 123 then
          (if a ≤ 121 then (if a ≤ 120 then (if a ≤ 119 then 8404 else 16667) else 8265) else (if a ≤ 122 then 8197 else 8131)) else
          (if a ≤ 126 then (if a ≤ 125 then (if a ≤ 124 then 8065 else 8000) else 15874) else (if a ≤ 127 then 7875 else 7813))))) else
    (if a ≤ 150 then
      (if a ≤ 139 then
        (if a ≤ 134 then
          (if a ≤ 131 then (if a ≤ 130 then (if a ≤ 129 then 7752 else 7726) else 7634) else (if a ≤ 133 then (if a ≤ 132 then 15152 else 7519) else 7463)) else
          (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 11112 else 7353) else 7300) else (if a ≤ 138 then 14493 else 7195))) else
        (if a ≤ 145 then
          (if a ≤ 142 then (if a ≤ 141 then (if a ≤ 140 then 10834 else 7093) else 7043) else (if a ≤ 144 then (if a ≤ 143 then 6994 else 14198) else 6897)) else
          (if a ≤ 148 then (if a ≤ 147 then (if a ≤ 146 then 6850 else 10205) else 6757) else (if a ≤ 149 then 6712 else 6667)))) else
      (if a ≤ 161 then
        (if a ≤ 156 then
          (if a ≤ 153 then (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else 6536) else (if a ≤ 155 then (if a ≤ 154 then 12988 else 6452) else 9616)) else
          (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else 6290) else (if a ≤ 160 then 6250 else 6212))) else
        (if a ≤ 166 then
          (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 12346 else 6135) else 6098) else (if a ≤ 165 then 9091 else 6025)) else
          (if a ≤ 169 then (if a ≤ 168 then (if a ≤ 167 then 5989 else 5953) else 5918) else (if a ≤ 170 then 5883 else 5848)))))))

private theorem cert166 : BlockCertificate 166 171 1000000 weight166 := by decide +kernel

theorem window_166_171 : CheckedRange 166 171 := checked_range_of_weights weight166 cert166

end Erdos542Packing
