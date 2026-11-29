module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight75 (a : ℕ) : ℕ :=
  (if a ≤ 38 then
  (if a ≤ 19 then
    (if a ≤ 9 then
      0 else
      (if a ≤ 14 then
        (if a ≤ 12 then (if a ≤ 11 then (if a ≤ 10 then 0 else 12122) else 0) else 0) else
        (if a ≤ 17 then (if a ≤ 16 then (if a ≤ 15 then 0 else 9293) else 9804) else (if a ≤ 18 then 0 else 8772)))) else
    (if a ≤ 29 then
      (if a ≤ 24 then
        (if a ≤ 22 then (if a ≤ 21 then 0 else 7576) else (if a ≤ 23 then 7247 else 0)) else
        (if a ≤ 27 then (if a ≤ 26 then (if a ≤ 25 then 0 else 19231) else 9524) else (if a ≤ 28 then 17858 else 17242))) else
      (if a ≤ 34 then
        (if a ≤ 32 then (if a ≤ 31 then (if a ≤ 30 then 0 else 16130) else 15625) else (if a ≤ 33 then 15152 else 14706)) else
        (if a ≤ 36 then (if a ≤ 35 then 6905 else 8334) else (if a ≤ 37 then 13514 else 26316))))) else
  (if a ≤ 58 then
    (if a ≤ 48 then
      (if a ≤ 43 then
        (if a ≤ 41 then (if a ≤ 40 then (if a ≤ 39 then 25642 else 25000) else 24391) else (if a ≤ 42 then 23810 else 23256)) else
        (if a ≤ 46 then (if a ≤ 45 then (if a ≤ 44 then 22728 else 22223) else 21740) else (if a ≤ 47 then 21277 else 21958))) else
      (if a ≤ 53 then
        (if a ≤ 51 then (if a ≤ 50 then (if a ≤ 49 then 20409 else 20000) else 19608) else (if a ≤ 52 then 19231 else 18868)) else
        (if a ≤ 56 then (if a ≤ 55 then (if a ≤ 54 then 27514 else 18182) else 17858) else (if a ≤ 57 then 17544 else 17242)))) else
    (if a ≤ 68 then
      (if a ≤ 63 then
        (if a ≤ 61 then (if a ≤ 60 then (if a ≤ 59 then 16950 else 33334) else 16394) else (if a ≤ 62 then 16130 else 23810)) else
        (if a ≤ 66 then (if a ≤ 65 then (if a ≤ 64 then 15625 else 15385) else 15152) else (if a ≤ 67 then 14926 else 14706))) else
      (if a ≤ 73 then
        (if a ≤ 71 then (if a ≤ 70 then (if a ≤ 69 then 14493 else 21667) else 14085) else (if a ≤ 72 then 19709 else 13699)) else
        (if a ≤ 75 then (if a ≤ 74 then 13514 else 20000) else (if a ≤ 76 then 13158 else 12988))))))

private theorem cert75 : BlockCertificate 75 77 1000000 weight75 := by decide +kernel

theorem window_75_77 : CheckedRange 75 77 := checked_range_of_weights weight75 cert75

end Erdos542Packing
