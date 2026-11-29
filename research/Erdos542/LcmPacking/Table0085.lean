module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight85 (a : ℕ) : ℕ :=
  (if a ≤ 44 then
  (if a ≤ 22 then
    (if a ≤ 11 then
      0 else
      (if a ≤ 17 then
        0 else
        (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 0 else 8772) else 0) else 0))) else
    (if a ≤ 33 then
      (if a ≤ 28 then
        (if a ≤ 25 then (if a ≤ 24 then (if a ≤ 23 then 7247 else 0) else 6667) else 0) else
        (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 17242 else 0) else 16130) else (if a ≤ 32 then 15625 else 0))) else
      (if a ≤ 39 then
        (if a ≤ 36 then (if a ≤ 35 then (if a ≤ 34 then 14706 else 0) else 10031) else (if a ≤ 38 then (if a ≤ 37 then 13514 else 13158) else 23077)) else
        (if a ≤ 42 then (if a ≤ 41 then (if a ≤ 40 then 12500 else 12196) else 0) else (if a ≤ 43 then 23256 else 22728))))) else
  (if a ≤ 66 then
    (if a ≤ 55 then
      (if a ≤ 50 then
        (if a ≤ 47 then (if a ≤ 46 then (if a ≤ 45 then 22223 else 21740) else 21277) else (if a ≤ 49 then (if a ≤ 48 then 20834 else 20409) else 20000)) else
        (if a ≤ 53 then (if a ≤ 52 then (if a ≤ 51 then 19608 else 19231) else 18868) else (if a ≤ 54 then 24692 else 18182))) else
      (if a ≤ 61 then
        (if a ≤ 58 then (if a ≤ 57 then (if a ≤ 56 then 17858 else 17544) else 17242) else (if a ≤ 60 then (if a ≤ 59 then 16950 else 33334) else 16394)) else
        (if a ≤ 64 then (if a ≤ 63 then (if a ≤ 62 then 16130 else 15874) else 15625) else (if a ≤ 65 then 15385 else 37013)))) else
    (if a ≤ 77 then
      (if a ≤ 72 then
        (if a ≤ 69 then (if a ≤ 68 then (if a ≤ 67 then 14926 else 14706) else 14493) else (if a ≤ 71 then (if a ≤ 70 then 28572 else 14085) else 20834)) else
        (if a ≤ 75 then (if a ≤ 74 then (if a ≤ 73 then 13699 else 13514) else 13334) else (if a ≤ 76 then 13158 else 12988))) else
      (if a ≤ 83 then
        (if a ≤ 80 then (if a ≤ 79 then (if a ≤ 78 then 19231 else 12659) else 12500) else (if a ≤ 82 then (if a ≤ 81 then 12346 else 12196) else 12049)) else
        (if a ≤ 86 then (if a ≤ 85 then (if a ≤ 84 then 31747 else 11765) else 11628) else (if a ≤ 87 then 11495 else 11364))))))

private theorem cert85 : BlockCertificate 85 88 1000000 weight85 := by decide +kernel

theorem window_85_88 : CheckedRange 85 88 := checked_range_of_weights weight85 cert85

end Erdos542Packing
