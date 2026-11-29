module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight82 (a : ℕ) : ℕ :=
  (if a ≤ 42 then
  (if a ≤ 21 then
    (if a ≤ 10 then
      0 else
      (if a ≤ 16 then
        0 else
        (if a ≤ 19 then (if a ≤ 18 then (if a ≤ 17 then 9804 else 0) else 8772) else (if a ≤ 20 then 0 else 7937)))) else
    (if a ≤ 32 then
      (if a ≤ 27 then
        (if a ≤ 24 then (if a ≤ 23 then (if a ≤ 22 then 6710 else 7247) else 0) else (if a ≤ 26 then (if a ≤ 25 then 6667 else 16667) else 0)) else
        (if a ≤ 30 then (if a ≤ 29 then (if a ≤ 28 then 17858 else 17242) else 1698) else (if a ≤ 31 then 16130 else 15625))) else
      (if a ≤ 37 then
        (if a ≤ 35 then (if a ≤ 34 then (if a ≤ 33 then 0 else 14706) else 6905) else (if a ≤ 36 then 0 else 13514)) else
        (if a ≤ 40 then (if a ≤ 39 then (if a ≤ 38 then 13158 else 0) else 12500) else (if a ≤ 41 then 12196 else 23810))))) else
  (if a ≤ 63 then
    (if a ≤ 53 then
      (if a ≤ 48 then
        (if a ≤ 45 then (if a ≤ 44 then (if a ≤ 43 then 23256 else 22728) else 22223) else (if a ≤ 47 then (if a ≤ 46 then 21740 else 21277) else 20834)) else
        (if a ≤ 51 then (if a ≤ 50 then (if a ≤ 49 then 20409 else 20000) else 19608) else (if a ≤ 52 then 19231 else 18868))) else
      (if a ≤ 58 then
        (if a ≤ 56 then (if a ≤ 55 then (if a ≤ 54 then 24692 else 18182) else 17858) else (if a ≤ 57 then 17544 else 17242)) else
        (if a ≤ 61 then (if a ≤ 60 then (if a ≤ 59 then 16950 else 31636) else 16394) else (if a ≤ 62 then 16130 else 15874)))) else
    (if a ≤ 74 then
      (if a ≤ 69 then
        (if a ≤ 66 then (if a ≤ 65 then (if a ≤ 64 then 15625 else 15385) else 30304) else (if a ≤ 68 then (if a ≤ 67 then 14926 else 14706) else 14493)) else
        (if a ≤ 72 then (if a ≤ 71 then (if a ≤ 70 then 21667 else 14085) else 30865) else (if a ≤ 73 then 13699 else 13514))) else
      (if a ≤ 79 then
        (if a ≤ 77 then (if a ≤ 76 then (if a ≤ 75 then 13334 else 13158) else 12988) else (if a ≤ 78 then 25642 else 12659)) else
        (if a ≤ 82 then (if a ≤ 81 then (if a ≤ 80 then 12500 else 12346) else 12196) else (if a ≤ 83 then 12049 else 11905))))))

private theorem cert82 : BlockCertificate 82 84 1000000 weight82 := by decide +kernel

theorem window_82_84 : CheckedRange 82 84 := checked_range_of_weights weight82 cert82

end Erdos542Packing
