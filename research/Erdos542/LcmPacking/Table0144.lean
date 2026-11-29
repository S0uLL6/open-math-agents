module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight144 (a : ℕ) : ℕ :=
  (if a ≤ 74 then
  (if a ≤ 37 then
    (if a ≤ 18 then
      0 else
      (if a ≤ 28 then
        (if a ≤ 23 then
          (if a ≤ 21 then 0 else (if a ≤ 22 then 0 else 5798)) else
          0) else
        (if a ≤ 33 then
          (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 5748 else 0) else 5377) else 0) else
          (if a ≤ 35 then 0 else (if a ≤ 36 then 0 else 4505))))) else
    (if a ≤ 56 then
      (if a ≤ 47 then
        (if a ≤ 42 then
          (if a ≤ 40 then (if a ≤ 39 then (if a ≤ 38 then 0 else 4274) else 0) else (if a ≤ 41 then 4066 else 0)) else
          (if a ≤ 45 then (if a ≤ 44 then (if a ≤ 43 then 3876 else 0) else 0) else (if a ≤ 46 then 3624 else 3547))) else
        (if a ≤ 52 then
          (if a ≤ 50 then (if a ≤ 49 then (if a ≤ 48 then 0 else 8901) else 0) else (if a ≤ 51 then 0 else 9616)) else
          (if a ≤ 54 then (if a ≤ 53 then 9434 else 0) else (if a ≤ 55 then 4293 else 8929)))) else
      (if a ≤ 65 then
        (if a ≤ 61 then
          (if a ≤ 59 then (if a ≤ 58 then (if a ≤ 57 then 8271 else 8621) else 8475) else (if a ≤ 60 then 6019 else 8197)) else
          (if a ≤ 63 then (if a ≤ 62 then 8065 else 0) else (if a ≤ 64 then 7813 else 7693))) else
        (if a ≤ 70 then
          (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 8839 else 7463) else 7353) else (if a ≤ 69 then 7247 else 0)) else
          (if a ≤ 72 then (if a ≤ 71 then 7043 else 4068) else (if a ≤ 73 then 13699 else 13514)))))) else
  (if a ≤ 112 then
    (if a ≤ 93 then
      (if a ≤ 84 then
        (if a ≤ 79 then
          (if a ≤ 77 then (if a ≤ 76 then (if a ≤ 75 then 13334 else 13158) else 12988) else (if a ≤ 78 then 12821 else 12659)) else
          (if a ≤ 82 then (if a ≤ 81 then (if a ≤ 80 then 12500 else 12346) else 12196) else (if a ≤ 83 then 12049 else 11905))) else
        (if a ≤ 89 then
          (if a ≤ 87 then (if a ≤ 86 then (if a ≤ 85 then 11765 else 11628) else 11495) else (if a ≤ 88 then 11364 else 11236)) else
          (if a ≤ 91 then (if a ≤ 90 then 14815 else 10990) else (if a ≤ 92 then 10870 else 10753)))) else
      (if a ≤ 103 then
        (if a ≤ 98 then
          (if a ≤ 96 then (if a ≤ 95 then (if a ≤ 94 then 10639 else 10527) else 15625) else (if a ≤ 97 then 10310 else 11508)) else
          (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 10102 else 20000) else 9901) else (if a ≤ 102 then 23950 else 9709))) else
        (if a ≤ 108 then
          (if a ≤ 106 then (if a ≤ 105 then (if a ≤ 104 then 9616 else 19842) else 9434) else (if a ≤ 107 then 9346 else 18519)) else
          (if a ≤ 110 then (if a ≤ 109 then 9175 else 13889) else (if a ≤ 111 then 9010 else 8929))))) else
    (if a ≤ 131 then
      (if a ≤ 122 then
        (if a ≤ 117 then
          (if a ≤ 115 then (if a ≤ 114 then (if a ≤ 113 then 8850 else 13158) else 8696) else (if a ≤ 116 then 8621 else 8548)) else
          (if a ≤ 120 then (if a ≤ 119 then (if a ≤ 118 then 8475 else 8404) else 12500) else (if a ≤ 121 then 8265 else 8197))) else
        (if a ≤ 127 then
          (if a ≤ 125 then (if a ≤ 124 then (if a ≤ 123 then 8131 else 8065) else 8000) else (if a ≤ 126 then 15874 else 7875)) else
          (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else (if a ≤ 130 then 7693 else 7634)))) else
      (if a ≤ 140 then
        (if a ≤ 136 then
          (if a ≤ 134 then (if a ≤ 133 then (if a ≤ 132 then 11364 else 7519) else 7463) else (if a ≤ 135 then 7408 else 7353)) else
          (if a ≤ 138 then (if a ≤ 137 then 7300 else 7247) else (if a ≤ 139 then 7195 else 14286))) else
        (if a ≤ 145 then
          (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else 6994) else (if a ≤ 144 then 9822 else 6897)) else
          (if a ≤ 147 then (if a ≤ 146 then 6850 else 6803) else (if a ≤ 148 then 6757 else 6712)))))))

private theorem cert144 : BlockCertificate 144 149 1000000 weight144 := by decide +kernel

theorem window_144_149 : CheckedRange 144 149 := checked_range_of_weights weight144 cert144

end Erdos542Packing
