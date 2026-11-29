module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight89 (a : ℕ) : ℕ :=
  (if a ≤ 45 then
  (if a ≤ 22 then
    (if a ≤ 11 then
      0 else
      (if a ≤ 17 then
        0 else
        (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 0 else 8772) else 0) else 0))) else
    (if a ≤ 34 then
      (if a ≤ 28 then
        (if a ≤ 25 then (if a ≤ 24 then (if a ≤ 23 then 7247 else 0) else 6667) else 0) else
        (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 5748 else 0) else 16130) else (if a ≤ 33 then (if a ≤ 32 then 15625 else 0) else 14706))) else
      (if a ≤ 40 then
        (if a ≤ 37 then (if a ≤ 36 then (if a ≤ 35 then 0 else 10031) else 13514) else (if a ≤ 39 then (if a ≤ 38 then 13158 else 23077) else 12500)) else
        (if a ≤ 43 then (if a ≤ 42 then (if a ≤ 41 then 12196 else 0) else 11628) else (if a ≤ 44 then 11364 else 22223))))) else
  (if a ≤ 68 then
    (if a ≤ 57 then
      (if a ≤ 51 then
        (if a ≤ 48 then (if a ≤ 47 then (if a ≤ 46 then 21740 else 21277) else 20834) else (if a ≤ 50 then (if a ≤ 49 then 20409 else 20000) else 19608)) else
        (if a ≤ 54 then (if a ≤ 53 then (if a ≤ 52 then 19231 else 18868) else 24692) else (if a ≤ 56 then (if a ≤ 55 then 18182 else 17858) else 17544))) else
      (if a ≤ 63 then
        (if a ≤ 60 then (if a ≤ 59 then (if a ≤ 58 then 17242 else 16950) else 33334) else (if a ≤ 62 then (if a ≤ 61 then 16394 else 16130) else 15874)) else
        (if a ≤ 66 then (if a ≤ 65 then (if a ≤ 64 then 15625 else 15385) else 37013) else (if a ≤ 67 then 14926 else 14706)))) else
    (if a ≤ 80 then
      (if a ≤ 74 then
        (if a ≤ 71 then (if a ≤ 70 then (if a ≤ 69 then 14493 else 28572) else 14085) else (if a ≤ 73 then (if a ≤ 72 then 20834 else 13699) else 13514)) else
        (if a ≤ 77 then (if a ≤ 76 then (if a ≤ 75 then 13334 else 13158) else 12988) else (if a ≤ 79 then (if a ≤ 78 then 19231 else 12659) else 12500))) else
      (if a ≤ 86 then
        (if a ≤ 83 then (if a ≤ 82 then (if a ≤ 81 then 12346 else 12196) else 12049) else (if a ≤ 85 then (if a ≤ 84 then 31747 else 11765) else 11628)) else
        (if a ≤ 89 then (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else 11236) else (if a ≤ 90 then 11112 else 10990))))))

private theorem cert89 : BlockCertificate 89 91 1000000 weight89 := by decide +kernel

theorem window_89_91 : CheckedRange 89 91 := checked_range_of_weights weight89 cert89

end Erdos542Packing
