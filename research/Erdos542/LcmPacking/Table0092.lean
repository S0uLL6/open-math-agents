module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight92 (a : ℕ) : ℕ :=
  (if a ≤ 47 then
  (if a ≤ 23 then
    (if a ≤ 11 then
      0 else
      (if a ≤ 17 then
        0 else
        (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 0 else 8772) else 556) else (if a ≤ 22 then (if a ≤ 21 then 0 else 6710) else 7247)))) else
    (if a ≤ 35 then
      (if a ≤ 29 then
        (if a ≤ 26 then 0 else (if a ≤ 28 then (if a ≤ 27 then 6173 else 0) else 5748)) else
        (if a ≤ 32 then (if a ≤ 31 then (if a ≤ 30 then 0 else 16130) else 15625) else (if a ≤ 34 then (if a ≤ 33 then 14286 else 14706) else 6747))) else
      (if a ≤ 41 then
        (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 0 else 13514) else 13158) else (if a ≤ 40 then (if a ≤ 39 then 0 else 12500) else 12196)) else
        (if a ≤ 44 then (if a ≤ 43 then (if a ≤ 42 then 13889 else 11628) else 11364) else (if a ≤ 46 then (if a ≤ 45 then 11112 else 10870) else 21277))))) else
  (if a ≤ 71 then
    (if a ≤ 59 then
      (if a ≤ 53 then
        (if a ≤ 50 then (if a ≤ 49 then (if a ≤ 48 then 20834 else 20409) else 20000) else (if a ≤ 52 then (if a ≤ 51 then 19608 else 19231) else 18868)) else
        (if a ≤ 56 then (if a ≤ 55 then (if a ≤ 54 then 18519 else 18182) else 17858) else (if a ≤ 58 then (if a ≤ 57 then 17544 else 17242) else 16950))) else
      (if a ≤ 65 then
        (if a ≤ 62 then (if a ≤ 61 then (if a ≤ 60 then 24445 else 16394) else 16130) else (if a ≤ 64 then (if a ≤ 63 then 15874 else 15625) else 15385)) else
        (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 16018 else 14926) else 14706) else (if a ≤ 70 then (if a ≤ 69 then 14493 else 21826) else 14085)))) else
    (if a ≤ 83 then
      (if a ≤ 77 then
        (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 27778 else 13699) else 13514) else (if a ≤ 76 then (if a ≤ 75 then 20000 else 13158) else 12988)) else
        (if a ≤ 80 then (if a ≤ 79 then (if a ≤ 78 then 31319 else 12659) else 12500) else (if a ≤ 82 then (if a ≤ 81 then 12346 else 12196) else 12049))) else
      (if a ≤ 89 then
        (if a ≤ 86 then (if a ≤ 85 then (if a ≤ 84 then 17858 else 11765) else 11628) else (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else 11236)) else
        (if a ≤ 92 then (if a ≤ 91 then (if a ≤ 90 then 11112 else 10990) else 10870) else (if a ≤ 94 then (if a ≤ 93 then 10753 else 10639) else 10527))))))

private theorem cert92 : BlockCertificate 92 95 1000000 weight92 := by decide +kernel

theorem window_92_95 : CheckedRange 92 95 := checked_range_of_weights weight92 cert92

end Erdos542Packing
