module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight96 (a : ℕ) : ℕ :=
  (if a ≤ 50 then
  (if a ≤ 25 then
    (if a ≤ 12 then
      (if a ≤ 6 then
        0 else
        (if a ≤ 9 then 0 else (if a ≤ 11 then (if a ≤ 10 then 0 else 6710) else 0))) else
      (if a ≤ 19 then
        (if a ≤ 16 then (if a ≤ 14 then 0 else (if a ≤ 15 then 0 else 487)) else 0) else
        (if a ≤ 22 then 0 else (if a ≤ 24 then (if a ≤ 23 then 7247 else 0) else 0)))) else
    (if a ≤ 38 then
      (if a ≤ 32 then
        (if a ≤ 29 then (if a ≤ 27 then (if a ≤ 26 then 0 else 6173) else (if a ≤ 28 then 0 else 5748)) else (if a ≤ 31 then (if a ≤ 30 then 0 else 5377) else 0)) else
        (if a ≤ 35 then (if a ≤ 34 then (if a ≤ 33 then 0 else 14706) else 6747) else (if a ≤ 37 then (if a ≤ 36 then 6945 else 13514) else 13158))) else
      (if a ≤ 44 then
        (if a ≤ 41 then (if a ≤ 40 then 0 else 12196) else (if a ≤ 43 then (if a ≤ 42 then 13889 else 11628) else 11364)) else
        (if a ≤ 47 then (if a ≤ 46 then (if a ≤ 45 then 0 else 10870) else 10639) else (if a ≤ 49 then (if a ≤ 48 then 5209 else 20409) else 20000))))) else
  (if a ≤ 76 then
    (if a ≤ 63 then
      (if a ≤ 57 then
        (if a ≤ 54 then (if a ≤ 52 then (if a ≤ 51 then 19608 else 19231) else (if a ≤ 53 then 18868 else 18519)) else (if a ≤ 56 then (if a ≤ 55 then 18182 else 17858) else 17544)) else
        (if a ≤ 60 then (if a ≤ 59 then (if a ≤ 58 then 17242 else 16950) else 24445) else (if a ≤ 62 then (if a ≤ 61 then 16394 else 16130) else 15874))) else
      (if a ≤ 70 then
        (if a ≤ 67 then (if a ≤ 65 then (if a ≤ 64 then 15625 else 15385) else (if a ≤ 66 then 30304 else 14926)) else (if a ≤ 69 then (if a ≤ 68 then 14706 else 14493) else 21826)) else
        (if a ≤ 73 then (if a ≤ 72 then (if a ≤ 71 then 14085 else 20834) else 13699) else (if a ≤ 75 then (if a ≤ 74 then 13514 else 20000) else 13158)))) else
    (if a ≤ 89 then
      (if a ≤ 83 then
        (if a ≤ 80 then (if a ≤ 78 then (if a ≤ 77 then 12988 else 31319) else (if a ≤ 79 then 12659 else 25556)) else (if a ≤ 82 then (if a ≤ 81 then 12346 else 12196) else 12049)) else
        (if a ≤ 86 then (if a ≤ 85 then (if a ≤ 84 then 17858 else 11765) else 11628) else (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else 11236))) else
      (if a ≤ 95 then
        (if a ≤ 92 then (if a ≤ 91 then (if a ≤ 90 then 22223 else 10990) else 10870) else (if a ≤ 94 then (if a ≤ 93 then 10753 else 10639) else 10527)) else
        (if a ≤ 98 then (if a ≤ 97 then (if a ≤ 96 then 15625 else 10310) else 10205) else (if a ≤ 100 then (if a ≤ 99 then 10102 else 10000) else 9901))))))

private theorem cert96 : BlockCertificate 96 101 1000000 weight96 := by decide +kernel

theorem window_96_101 : CheckedRange 96 101 := checked_range_of_weights weight96 cert96

end Erdos542Packing
