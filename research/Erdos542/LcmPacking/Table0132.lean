module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight132 (a : ℕ) : ℕ :=
  (if a ≤ 68 then
  (if a ≤ 34 then
    (if a ≤ 17 then
      (if a ≤ 8 then
        0 else
        (if a ≤ 13 then
          (if a ≤ 11 then 0 else (if a ≤ 12 then 0 else 5678)) else
          0)) else
      (if a ≤ 26 then
        0 else
        (if a ≤ 30 then (if a ≤ 28 then (if a ≤ 27 then 6173 else 0) else (if a ≤ 29 then 5748 else 0)) else (if a ≤ 32 then (if a ≤ 31 then 5377 else 0) else 0)))) else
    (if a ≤ 51 then
      (if a ≤ 43 then
        (if a ≤ 39 then
          (if a ≤ 37 then (if a ≤ 36 then 0 else 4505) else (if a ≤ 38 then 11404 else 4274)) else
          (if a ≤ 41 then (if a ≤ 40 then 0 else 4066) else (if a ≤ 42 then 0 else 3876))) else
        (if a ≤ 47 then (if a ≤ 45 then 0 else (if a ≤ 46 then 10870 else 10639)) else (if a ≤ 49 then (if a ≤ 48 then 0 else 10205) else (if a ≤ 50 then 0 else 9244)))) else
      (if a ≤ 60 then
        (if a ≤ 56 then
          (if a ≤ 54 then (if a ≤ 53 then (if a ≤ 52 then 9616 else 9434) else 4630) else (if a ≤ 55 then 4293 else 4713)) else
          (if a ≤ 58 then (if a ≤ 57 then 0 else 8621) else (if a ≤ 59 then 8475 else 0))) else
        (if a ≤ 64 then (if a ≤ 62 then (if a ≤ 61 then 8197 else 8065) else (if a ≤ 63 then 4649 else 7813)) else (if a ≤ 66 then (if a ≤ 65 then 7693 else 0) else (if a ≤ 67 then 14926 else 14706)))))) else
  (if a ≤ 103 then
    (if a ≤ 86 then
      (if a ≤ 77 then
        (if a ≤ 73 then
          (if a ≤ 71 then (if a ≤ 70 then (if a ≤ 69 then 14493 else 14286) else 14085) else (if a ≤ 72 then 13889 else 13699)) else
          (if a ≤ 75 then (if a ≤ 74 then 13514 else 13334) else (if a ≤ 76 then 13158 else 12988))) else
        (if a ≤ 82 then
          (if a ≤ 80 then (if a ≤ 79 then (if a ≤ 78 then 12821 else 12659) else 12500) else (if a ≤ 81 then 12346 else 12196)) else
          (if a ≤ 84 then (if a ≤ 83 then 12049 else 17461) else (if a ≤ 85 then 11765 else 11628)))) else
      (if a ≤ 95 then
        (if a ≤ 91 then
          (if a ≤ 89 then (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else 11236) else (if a ≤ 90 then 22223 else 10990)) else
          (if a ≤ 93 then (if a ≤ 92 then 10870 else 10753) else (if a ≤ 94 then 10639 else 10527))) else
        (if a ≤ 99 then (if a ≤ 97 then (if a ≤ 96 then 20834 else 10310) else (if a ≤ 98 then 10205 else 10102)) else (if a ≤ 101 then (if a ≤ 100 then 20000 else 9901) else (if a ≤ 102 then 14706 else 9709))))) else
    (if a ≤ 120 then
      (if a ≤ 112 then
        (if a ≤ 108 then
          (if a ≤ 106 then (if a ≤ 105 then (if a ≤ 104 then 9616 else 14286) else 9434) else (if a ≤ 107 then 9346 else 13889)) else
          (if a ≤ 110 then (if a ≤ 109 then 9175 else 13889) else (if a ≤ 111 then 9010 else 13542))) else
        (if a ≤ 116 then (if a ≤ 114 then (if a ≤ 113 then 8850 else 17544) else (if a ≤ 115 then 8696 else 8621)) else (if a ≤ 118 then (if a ≤ 117 then 8548 else 8475) else (if a ≤ 119 then 8404 else 17500)))) else
      (if a ≤ 129 then
        (if a ≤ 125 then
          (if a ≤ 123 then (if a ≤ 122 then (if a ≤ 121 then 8265 else 8197) else 8131) else (if a ≤ 124 then 8065 else 8000)) else
          (if a ≤ 127 then (if a ≤ 126 then 11225 else 7875) else (if a ≤ 128 then 7813 else 7752))) else
        (if a ≤ 133 then (if a ≤ 131 then (if a ≤ 130 then 7693 else 7634) else (if a ≤ 132 then 20203 else 7519)) else (if a ≤ 135 then (if a ≤ 134 then 7463 else 7408) else (if a ≤ 136 then 7353 else 7300)))))))

private theorem cert132 : BlockCertificate 132 137 1000000 weight132 := by decide +kernel

theorem window_132_137 : CheckedRange 132 137 := checked_range_of_weights weight132 cert132

end Erdos542Packing
