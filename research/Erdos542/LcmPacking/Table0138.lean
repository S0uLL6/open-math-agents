module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight138 (a : ℕ) : ℕ :=
  (if a ≤ 71 then
  (if a ≤ 35 then
    (if a ≤ 17 then
      (if a ≤ 8 then
        0 else
        (if a ≤ 13 then
          (if a ≤ 11 then 0 else (if a ≤ 12 then 0 else 5678)) else
          0)) else
      (if a ≤ 26 then
        (if a ≤ 22 then
          0 else
          (if a ≤ 24 then (if a ≤ 23 then 5798 else 0) else 0)) else
        (if a ≤ 31 then
          (if a ≤ 29 then (if a ≤ 28 then 0 else 5748) else (if a ≤ 30 then 0 else 5377)) else
          (if a ≤ 33 then 0 else (if a ≤ 34 then 0 else 397))))) else
    (if a ≤ 53 then
      (if a ≤ 44 then
        (if a ≤ 40 then
          (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 0 else 4505) else 0) else (if a ≤ 39 then 4274 else 0)) else
          (if a ≤ 42 then (if a ≤ 41 then 4066 else 0) else (if a ≤ 43 then 3876 else 0))) else
        (if a ≤ 49 then
          (if a ≤ 47 then (if a ≤ 46 then (if a ≤ 45 then 0 else 3624) else 10639) else (if a ≤ 48 then 0 else 10205)) else
          (if a ≤ 51 then (if a ≤ 50 then 1019 else 9244) else (if a ≤ 52 then 9616 else 9434)))) else
      (if a ≤ 62 then
        (if a ≤ 58 then
          (if a ≤ 56 then (if a ≤ 55 then (if a ≤ 54 then 0 else 4293) else 0) else (if a ≤ 57 then 0 else 8621)) else
          (if a ≤ 60 then (if a ≤ 59 then 8475 else 0) else (if a ≤ 61 then 8197 else 8065))) else
        (if a ≤ 67 then
          (if a ≤ 65 then (if a ≤ 64 then (if a ≤ 63 then 0 else 7813) else 7693) else (if a ≤ 66 then 8839 else 7463)) else
          (if a ≤ 69 then (if a ≤ 68 then 7353 else 7247) else (if a ≤ 70 then 14286 else 14085)))))) else
  (if a ≤ 107 then
    (if a ≤ 89 then
      (if a ≤ 80 then
        (if a ≤ 76 then
          (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 13889 else 13699) else 13514) else (if a ≤ 75 then 13334 else 13158)) else
          (if a ≤ 78 then (if a ≤ 77 then 12988 else 12821) else (if a ≤ 79 then 12659 else 12500))) else
        (if a ≤ 85 then
          (if a ≤ 83 then (if a ≤ 82 then (if a ≤ 81 then 12346 else 12196) else 12049) else (if a ≤ 84 then 17858 else 11765)) else
          (if a ≤ 87 then (if a ≤ 86 then 11628 else 11495) else (if a ≤ 88 then 11364 else 11236)))) else
      (if a ≤ 98 then
        (if a ≤ 94 then
          (if a ≤ 92 then (if a ≤ 91 then (if a ≤ 90 then 14815 else 10990) else 10870) else (if a ≤ 93 then 10753 else 10639)) else
          (if a ≤ 96 then (if a ≤ 95 then 10527 else 20834) else (if a ≤ 97 then 10310 else 10205))) else
        (if a ≤ 103 then
          (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 10102 else 18982) else 9901) else (if a ≤ 102 then 14706 else 9709)) else
          (if a ≤ 105 then (if a ≤ 104 then 9616 else 13889) else (if a ≤ 106 then 9434 else 9346))))) else
    (if a ≤ 125 then
      (if a ≤ 116 then
        (if a ≤ 112 then
          (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 18519 else 9175) else 13889) else (if a ≤ 111 then 9010 else 17858)) else
          (if a ≤ 114 then (if a ≤ 113 then 8850 else 21429) else (if a ≤ 115 then 8696 else 8621))) else
        (if a ≤ 121 then
          (if a ≤ 119 then (if a ≤ 118 then (if a ≤ 117 then 8548 else 8475) else 8404) else (if a ≤ 120 then 18519 else 8265)) else
          (if a ≤ 123 then (if a ≤ 122 then 8197 else 8131) else (if a ≤ 124 then 8065 else 8000)))) else
      (if a ≤ 134 then
        (if a ≤ 130 then
          (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 15874 else 7875) else 7813) else (if a ≤ 129 then 7752 else 7693)) else
          (if a ≤ 132 then (if a ≤ 131 then 7634 else 11364) else (if a ≤ 133 then 7519 else 7463))) else
        (if a ≤ 139 then
          (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 7408 else 7353) else 7300) else (if a ≤ 138 then 7247 else 7195)) else
          (if a ≤ 141 then (if a ≤ 140 then 7143 else 7093) else (if a ≤ 142 then 7043 else 6994)))))))

private theorem cert138 : BlockCertificate 138 143 1000000 weight138 := by decide +kernel

theorem window_138_143 : CheckedRange 138 143 := checked_range_of_weights weight138 cert138

end Erdos542Packing
