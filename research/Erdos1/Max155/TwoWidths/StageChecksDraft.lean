module
public import StageData
@[expose] public section
namespace OMA.SumDistinct9.TwoWidths

def nextLayer (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def goodRow (r k : ℕ) := rowOK (stages r (k+1)) (nextLayer r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_0_0 : Holds (everyFrom (goodRow 1 0) 0 4 = true) := ⟨by decide +kernel⟩
theorem stage_1_0 : verifyStage (stages 1 (0+1)) (nextLayer 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (nextLayer 1 0) 4 rfl
    (every_append 4 (every_zero (goodRow 1 0)) rows_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_1_0 : Holds (everyFrom (goodRow 1 1) 0 8 = true) := ⟨by decide +kernel⟩
theorem stage_1_1 : verifyStage (stages 1 (1+1)) (nextLayer 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (nextLayer 1 1) 8 rfl
    (every_append 8 (every_zero (goodRow 1 1)) rows_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_2_0 : Holds (everyFrom (goodRow 1 2) 0 16 = true) := ⟨by decide +kernel⟩
theorem stage_1_2 : verifyStage (stages 1 (2+1)) (nextLayer 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (nextLayer 1 2) 16 rfl
    (every_append 16 (every_zero (goodRow 1 2)) rows_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_3_0 : Holds (everyFrom (goodRow 1 3) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_1_3 : verifyStage (stages 1 (3+1)) (nextLayer 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (nextLayer 1 3) 32 rfl
    (every_append 32 (every_zero (goodRow 1 3)) rows_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_4_0 : Holds (everyFrom (goodRow 1 4) 0 60 = true) := ⟨by decide +kernel⟩
theorem stage_1_4 : verifyStage (stages 1 (4+1)) (nextLayer 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (nextLayer 1 4) 60 rfl
    (every_append 60 (every_zero (goodRow 1 4)) rows_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_5_0 : Holds (everyFrom (goodRow 1 5) 0 56 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_5_1 : Holds (everyFrom (goodRow 1 5) 56 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_5_2 : Holds (everyFrom (goodRow 1 5) 93 8 = true) := ⟨by decide +kernel⟩
theorem stage_1_5 : verifyStage (stages 1 (5+1)) (nextLayer 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (nextLayer 1 5) 101 rfl
    (every_append 101 (every_append 93 (every_append 56 (every_zero (goodRow 1 5)) rows_1_5_0.out rfl) rows_1_5_1.out rfl) rows_1_5_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_0 : Holds (everyFrom (goodRow 1 6) 0 73 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_1 : Holds (everyFrom (goodRow 1 6) 73 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_2 : Holds (everyFrom (goodRow 1 6) 92 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_3 : Holds (everyFrom (goodRow 1 6) 99 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_4 : Holds (everyFrom (goodRow 1 6) 141 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_1_6_5 : Holds (everyFrom (goodRow 1 6) 155 4 = true) := ⟨by decide +kernel⟩
theorem stage_1_6 : verifyStage (stages 1 (6+1)) (nextLayer 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (nextLayer 1 6) 159 rfl
    (every_append 159 (every_append 155 (every_append 141 (every_append 99 (every_append 92 (every_append 73 (every_zero (goodRow 1 6)) rows_1_6_0.out rfl) rows_1_6_1.out rfl) rows_1_6_2.out rfl) rows_1_6_3.out rfl) rows_1_6_4.out rfl) rows_1_6_5.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_1_0
  · exact stage_1_1
  · exact stage_1_2
  · exact stage_1_3
  · exact stage_1_4
  · exact stage_1_5
  · exact stage_1_6
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_0_0 : Holds (everyFrom (goodRow 2 0) 0 8 = true) := ⟨by decide +kernel⟩
theorem stage_2_0 : verifyStage (stages 2 (0+1)) (nextLayer 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (nextLayer 2 0) 8 rfl
    (every_append 8 (every_zero (goodRow 2 0)) rows_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_1_0 : Holds (everyFrom (goodRow 2 1) 0 16 = true) := ⟨by decide +kernel⟩
theorem stage_2_1 : verifyStage (stages 2 (1+1)) (nextLayer 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (nextLayer 2 1) 16 rfl
    (every_append 16 (every_zero (goodRow 2 1)) rows_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_2_0 : Holds (everyFrom (goodRow 2 2) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_2_2 : verifyStage (stages 2 (2+1)) (nextLayer 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (nextLayer 2 2) 32 rfl
    (every_append 32 (every_zero (goodRow 2 2)) rows_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_3_0 : Holds (everyFrom (goodRow 2 3) 0 57 = true) := ⟨by decide +kernel⟩
theorem stage_2_3 : verifyStage (stages 2 (3+1)) (nextLayer 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (nextLayer 2 3) 57 rfl
    (every_append 57 (every_zero (goodRow 2 3)) rows_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_4_0 : Holds (everyFrom (goodRow 2 4) 0 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_4_1 : Holds (everyFrom (goodRow 2 4) 48 40 = true) := ⟨by decide +kernel⟩
theorem stage_2_4 : verifyStage (stages 2 (4+1)) (nextLayer 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (nextLayer 2 4) 88 rfl
    (every_append 88 (every_append 48 (every_zero (goodRow 2 4)) rows_2_4_0.out rfl) rows_2_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_5_0 : Holds (everyFrom (goodRow 2 5) 0 119 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_2_5_1 : Holds (everyFrom (goodRow 2 5) 119 14 = true) := ⟨by decide +kernel⟩
theorem stage_2_5 : verifyStage (stages 2 (5+1)) (nextLayer 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (nextLayer 2 5) 133 rfl
    (every_append 133 (every_append 119 (every_zero (goodRow 2 5)) rows_2_5_0.out rfl) rows_2_5_1.out rfl)

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_2_0
  · exact stage_2_1
  · exact stage_2_2
  · exact stage_2_3
  · exact stage_2_4
  · exact stage_2_5
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_0_0 : Holds (everyFrom (goodRow 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem stage_3_0 : verifyStage (stages 3 (0+1)) (nextLayer 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (nextLayer 3 0) 16 rfl
    (every_append 16 (every_zero (goodRow 3 0)) rows_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_1_0 : Holds (everyFrom (goodRow 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_3_1 : verifyStage (stages 3 (1+1)) (nextLayer 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (nextLayer 3 1) 32 rfl
    (every_append 32 (every_zero (goodRow 3 1)) rows_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_2_0 : Holds (everyFrom (goodRow 3 2) 0 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_2_1 : Holds (everyFrom (goodRow 3 2) 42 17 = true) := ⟨by decide +kernel⟩
theorem stage_3_2 : verifyStage (stages 3 (2+1)) (nextLayer 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (nextLayer 3 2) 59 rfl
    (every_append 59 (every_append 42 (every_zero (goodRow 3 2)) rows_3_2_0.out rfl) rows_3_2_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_3_0 : Holds (everyFrom (goodRow 3 3) 0 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_3_1 : Holds (everyFrom (goodRow 3 3) 46 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_3_2 : Holds (everyFrom (goodRow 3 3) 62 37 = true) := ⟨by decide +kernel⟩
theorem stage_3_3 : verifyStage (stages 3 (3+1)) (nextLayer 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (nextLayer 3 3) 99 rfl
    (every_append 99 (every_append 62 (every_append 46 (every_zero (goodRow 3 3)) rows_3_3_0.out rfl) rows_3_3_1.out rfl) rows_3_3_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_0 : Holds (everyFrom (goodRow 3 4) 0 68 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_1 : Holds (everyFrom (goodRow 3 4) 68 58 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_2 : Holds (everyFrom (goodRow 3 4) 126 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_3_4_3 : Holds (everyFrom (goodRow 3 4) 144 5 = true) := ⟨by decide +kernel⟩
theorem stage_3_4 : verifyStage (stages 3 (4+1)) (nextLayer 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (nextLayer 3 4) 149 rfl
    (every_append 149 (every_append 144 (every_append 126 (every_append 68 (every_zero (goodRow 3 4)) rows_3_4_0.out rfl) rows_3_4_1.out rfl) rows_3_4_2.out rfl) rows_3_4_3.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_3_0
  · exact stage_3_1
  · exact stage_3_2
  · exact stage_3_3
  · exact stage_3_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_0_0 : Holds (everyFrom (goodRow 4 0) 0 32 = true) := ⟨by decide +kernel⟩
theorem stage_4_0 : verifyStage (stages 4 (0+1)) (nextLayer 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (nextLayer 4 0) 32 rfl
    (every_append 32 (every_zero (goodRow 4 0)) rows_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_1_0 : Holds (everyFrom (goodRow 4 1) 0 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_1_1 : Holds (everyFrom (goodRow 4 1) 39 19 = true) := ⟨by decide +kernel⟩
theorem stage_4_1 : verifyStage (stages 4 (1+1)) (nextLayer 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (nextLayer 4 1) 58 rfl
    (every_append 58 (every_append 39 (every_zero (goodRow 4 1)) rows_4_1_0.out rfl) rows_4_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_2_0 : Holds (everyFrom (goodRow 4 2) 0 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_2_1 : Holds (everyFrom (goodRow 4 2) 44 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_2_2 : Holds (everyFrom (goodRow 4 2) 71 20 = true) := ⟨by decide +kernel⟩
theorem stage_4_2 : verifyStage (stages 4 (2+1)) (nextLayer 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (nextLayer 4 2) 91 rfl
    (every_append 91 (every_append 71 (every_append 44 (every_zero (goodRow 4 2)) rows_4_2_0.out rfl) rows_4_2_1.out rfl) rows_4_2_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_3_0 : Holds (everyFrom (goodRow 4 3) 0 91 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_3_1 : Holds (everyFrom (goodRow 4 3) 91 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_4_3_2 : Holds (everyFrom (goodRow 4 3) 127 9 = true) := ⟨by decide +kernel⟩
theorem stage_4_3 : verifyStage (stages 4 (3+1)) (nextLayer 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (nextLayer 4 3) 136 rfl
    (every_append 136 (every_append 127 (every_append 91 (every_zero (goodRow 4 3)) rows_4_3_0.out rfl) rows_4_3_1.out rfl) rows_4_3_2.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_4_0
  · exact stage_4_1
  · exact stage_4_2
  · exact stage_4_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_0 : Holds (everyFrom (goodRow 5 0) 0 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_1 : Holds (everyFrom (goodRow 5 0) 20 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_2 : Holds (everyFrom (goodRow 5 0) 31 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_0_3 : Holds (everyFrom (goodRow 5 0) 49 11 = true) := ⟨by decide +kernel⟩
theorem stage_5_0 : verifyStage (stages 5 (0+1)) (nextLayer 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (nextLayer 5 0) 60 rfl
    (every_append 60 (every_append 49 (every_append 31 (every_append 20 (every_zero (goodRow 5 0)) rows_5_0_0.out rfl) rows_5_0_1.out rfl) rows_5_0_2.out rfl) rows_5_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_0 : Holds (everyFrom (goodRow 5 1) 0 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_1 : Holds (everyFrom (goodRow 5 1) 42 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_2 : Holds (everyFrom (goodRow 5 1) 51 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_3 : Holds (everyFrom (goodRow 5 1) 71 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_1_4 : Holds (everyFrom (goodRow 5 1) 84 11 = true) := ⟨by decide +kernel⟩
theorem stage_5_1 : verifyStage (stages 5 (1+1)) (nextLayer 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (nextLayer 5 1) 95 rfl
    (every_append 95 (every_append 84 (every_append 71 (every_append 51 (every_append 42 (every_zero (goodRow 5 1)) rows_5_1_0.out rfl) rows_5_1_1.out rfl) rows_5_1_2.out rfl) rows_5_1_3.out rfl) rows_5_1_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_2_0 : Holds (everyFrom (goodRow 5 2) 0 94 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_2_1 : Holds (everyFrom (goodRow 5 2) 94 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_5_2_2 : Holds (everyFrom (goodRow 5 2) 136 6 = true) := ⟨by decide +kernel⟩
theorem stage_5_2 : verifyStage (stages 5 (2+1)) (nextLayer 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (nextLayer 5 2) 142 rfl
    (every_append 142 (every_append 136 (every_append 94 (every_zero (goodRow 5 2)) rows_5_2_0.out rfl) rows_5_2_1.out rfl) rows_5_2_2.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_5_0
  · exact stage_5_1
  · exact stage_5_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_0 : Holds (everyFrom (goodRow 6 0) 0 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_1 : Holds (everyFrom (goodRow 6 0) 40 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_2 : Holds (everyFrom (goodRow 6 0) 49 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_3 : Holds (everyFrom (goodRow 6 0) 67 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_0_4 : Holds (everyFrom (goodRow 6 0) 83 12 = true) := ⟨by decide +kernel⟩
theorem stage_6_0 : verifyStage (stages 6 (0+1)) (nextLayer 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (nextLayer 6 0) 95 rfl
    (every_append 95 (every_append 83 (every_append 67 (every_append 49 (every_append 40 (every_zero (goodRow 6 0)) rows_6_0_0.out rfl) rows_6_0_1.out rfl) rows_6_0_2.out rfl) rows_6_0_3.out rfl) rows_6_0_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_1_0 : Holds (everyFrom (goodRow 6 1) 0 92 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_1_1 : Holds (everyFrom (goodRow 6 1) 92 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_6_1_2 : Holds (everyFrom (goodRow 6 1) 129 10 = true) := ⟨by decide +kernel⟩
theorem stage_6_1 : verifyStage (stages 6 (1+1)) (nextLayer 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (nextLayer 6 1) 139 rfl
    (every_append 139 (every_append 129 (every_append 92 (every_zero (goodRow 6 1)) rows_6_1_0.out rfl) rows_6_1_1.out rfl) rows_6_1_2.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_6_0
  · exact stage_6_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_7_0_0 : Holds (everyFrom (goodRow 7 0) 0 105 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_7_0_1 : Holds (everyFrom (goodRow 7 0) 105 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rows_7_0_2 : Holds (everyFrom (goodRow 7 0) 138 4 = true) := ⟨by decide +kernel⟩
theorem stage_7_0 : verifyStage (stages 7 (0+1)) (nextLayer 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (nextLayer 7 0) 142 rfl
    (every_append 142 (every_append 138 (every_append 105 (every_zero (goodRow 7 0)) rows_7_0_0.out rfl) rows_7_0_1.out rfl) rows_7_0_2.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact stage_7_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_8 : verifiedLayers stages 8 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem allStages (r : ℕ) (low : 1 ≤ r) (hi : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
  · exact verified_8

def lowerRank : ℕ → ℕ → ℕ
  | 143,1 => 21
  | 143,2 => 66
  | 143,3 => 100
  | 143,4 => 123
  | 143,5 => 137
  | 143,6 => 140
  | 143,7 => 142
  | 143,8 => 143
  | 144,1 => 17
  | 144,2 => 62
  | 144,3 => 94
  | 144,4 => 119
  | 144,5 => 134
  | 144,6 => 136
  | 144,7 => 141
  | 144,8 => 143
  | 145,1 => 14
  | 145,2 => 53
  | 145,3 => 80
  | 145,4 => 108
  | 145,5 => 125
  | 145,6 => 131
  | 145,7 => 141
  | 145,8 => 143
  | 146,1 => 11
  | 146,2 => 48
  | 146,3 => 72
  | 146,4 => 102
  | 146,5 => 118
  | 146,6 => 131
  | 146,7 => 141
  | 146,8 => 143
  | 147,1 => 9
  | 147,2 => 44
  | 147,3 => 66
  | 147,4 => 98
  | 147,5 => 116
  | 147,6 => 130
  | 147,7 => 140
  | 147,8 => 143
  | 148,1 => 8
  | 148,2 => 40
  | 148,3 => 60
  | 148,4 => 94
  | 148,5 => 115
  | 148,6 => 129
  | 148,7 => 138
  | 148,8 => 143
  | 149,1 => 5
  | 149,2 => 37
  | 149,3 => 58
  | 149,4 => 90
  | 149,5 => 112
  | 149,6 => 128
  | 149,7 => 138
  | 149,8 => 143
  | 150,1 => 4
  | 150,2 => 34
  | 150,3 => 56
  | 150,4 => 87
  | 150,5 => 110
  | 150,6 => 126
  | 150,7 => 138
  | 150,8 => 143
  | _,_ => 0

def rankCut : ℕ → ℕ → ℕ
  | 143,1 => 219
  | 143,2 => 182
  | 143,3 => 182
  | 143,4 => 185
  | 143,5 => 187
  | 143,6 => 187
  | 143,7 => 180
  | 143,8 => 178
  | 144,1 => 221
  | 144,2 => 182
  | 144,3 => 182
  | 144,4 => 185
  | 144,5 => 186
  | 144,6 => 186
  | 144,7 => 184
  | 144,8 => 178
  | 145,1 => 222
  | 145,2 => 183
  | 145,3 => 184
  | 145,4 => 183
  | 145,5 => 184
  | 145,6 => 179
  | 145,7 => 184
  | 145,8 => 178
  | 146,1 => 221
  | 146,2 => 183
  | 146,3 => 182
  | 146,4 => 183
  | 146,5 => 182
  | 146,6 => 182
  | 146,7 => 184
  | 146,8 => 178
  | 147,1 => 205
  | 147,2 => 181
  | 147,3 => 182
  | 147,4 => 182
  | 147,5 => 197
  | 147,6 => 182
  | 147,7 => 186
  | 147,8 => 178
  | 148,1 => 204
  | 148,2 => 180
  | 148,3 => 182
  | 148,4 => 187
  | 148,5 => 195
  | 148,6 => 183
  | 148,7 => 198
  | 148,8 => 178
  | 149,1 => 137
  | 149,2 => 179
  | 149,3 => 208
  | 149,4 => 180
  | 149,5 => 193
  | 149,6 => 185
  | 149,7 => 198
  | 149,8 => 178
  | 150,1 => 132
  | 150,2 => 175
  | 150,3 => 208
  | 150,4 => 185
  | 150,5 => 196
  | 150,6 => 193
  | 150,7 => 198
  | 150,8 => 178
  | _,_ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_1 : Holds (lowerRank 143 1 ≤
    lastStep 8 (rankCut 143 1) 143 (155-143) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_1 : Holds (lowerRank 144 1 ≤
    lastStep 8 (rankCut 144 1) 144 (155-144) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_1 : Holds (lowerRank 145 1 ≤
    lastStep 8 (rankCut 145 1) 145 (155-145) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_1 : Holds (lowerRank 146 1 ≤
    lastStep 8 (rankCut 146 1) 146 (155-146) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_1 : Holds (lowerRank 147 1 ≤
    lastStep 8 (rankCut 147 1) 147 (155-147) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_1 : Holds (lowerRank 148 1 ≤
    lastStep 8 (rankCut 148 1) 148 (155-148) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_1 : Holds (lowerRank 149 1 ≤
    lastStep 8 (rankCut 149 1) 149 (155-149) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_1 : Holds (lowerRank 150 1 ≤
    lastStep 8 (rankCut 150 1) 150 (155-150) (certified stages 1 (8-1))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_2 : Holds (lowerRank 143 2 ≤
    lastStep 8 (rankCut 143 2) 143 (155-143) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_2 : Holds (lowerRank 144 2 ≤
    lastStep 8 (rankCut 144 2) 144 (155-144) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_2 : Holds (lowerRank 145 2 ≤
    lastStep 8 (rankCut 145 2) 145 (155-145) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_2 : Holds (lowerRank 146 2 ≤
    lastStep 8 (rankCut 146 2) 146 (155-146) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_2 : Holds (lowerRank 147 2 ≤
    lastStep 8 (rankCut 147 2) 147 (155-147) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_2 : Holds (lowerRank 148 2 ≤
    lastStep 8 (rankCut 148 2) 148 (155-148) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_2 : Holds (lowerRank 149 2 ≤
    lastStep 8 (rankCut 149 2) 149 (155-149) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_2 : Holds (lowerRank 150 2 ≤
    lastStep 8 (rankCut 150 2) 150 (155-150) (certified stages 2 (8-2))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_3 : Holds (lowerRank 143 3 ≤
    lastStep 8 (rankCut 143 3) 143 (155-143) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_3 : Holds (lowerRank 144 3 ≤
    lastStep 8 (rankCut 144 3) 144 (155-144) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_3 : Holds (lowerRank 145 3 ≤
    lastStep 8 (rankCut 145 3) 145 (155-145) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_3 : Holds (lowerRank 146 3 ≤
    lastStep 8 (rankCut 146 3) 146 (155-146) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_3 : Holds (lowerRank 147 3 ≤
    lastStep 8 (rankCut 147 3) 147 (155-147) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_3 : Holds (lowerRank 148 3 ≤
    lastStep 8 (rankCut 148 3) 148 (155-148) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_3 : Holds (lowerRank 149 3 ≤
    lastStep 8 (rankCut 149 3) 149 (155-149) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_3 : Holds (lowerRank 150 3 ≤
    lastStep 8 (rankCut 150 3) 150 (155-150) (certified stages 3 (8-3))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_4 : Holds (lowerRank 143 4 ≤
    lastStep 8 (rankCut 143 4) 143 (155-143) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_4 : Holds (lowerRank 144 4 ≤
    lastStep 8 (rankCut 144 4) 144 (155-144) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_4 : Holds (lowerRank 145 4 ≤
    lastStep 8 (rankCut 145 4) 145 (155-145) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_4 : Holds (lowerRank 146 4 ≤
    lastStep 8 (rankCut 146 4) 146 (155-146) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_4 : Holds (lowerRank 147 4 ≤
    lastStep 8 (rankCut 147 4) 147 (155-147) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_4 : Holds (lowerRank 148 4 ≤
    lastStep 8 (rankCut 148 4) 148 (155-148) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_4 : Holds (lowerRank 149 4 ≤
    lastStep 8 (rankCut 149 4) 149 (155-149) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_4 : Holds (lowerRank 150 4 ≤
    lastStep 8 (rankCut 150 4) 150 (155-150) (certified stages 4 (8-4))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_5 : Holds (lowerRank 143 5 ≤
    lastStep 8 (rankCut 143 5) 143 (155-143) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_5 : Holds (lowerRank 144 5 ≤
    lastStep 8 (rankCut 144 5) 144 (155-144) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_5 : Holds (lowerRank 145 5 ≤
    lastStep 8 (rankCut 145 5) 145 (155-145) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_5 : Holds (lowerRank 146 5 ≤
    lastStep 8 (rankCut 146 5) 146 (155-146) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_5 : Holds (lowerRank 147 5 ≤
    lastStep 8 (rankCut 147 5) 147 (155-147) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_5 : Holds (lowerRank 148 5 ≤
    lastStep 8 (rankCut 148 5) 148 (155-148) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_5 : Holds (lowerRank 149 5 ≤
    lastStep 8 (rankCut 149 5) 149 (155-149) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_5 : Holds (lowerRank 150 5 ≤
    lastStep 8 (rankCut 150 5) 150 (155-150) (certified stages 5 (8-5))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_6 : Holds (lowerRank 143 6 ≤
    lastStep 8 (rankCut 143 6) 143 (155-143) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_6 : Holds (lowerRank 144 6 ≤
    lastStep 8 (rankCut 144 6) 144 (155-144) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_6 : Holds (lowerRank 145 6 ≤
    lastStep 8 (rankCut 145 6) 145 (155-145) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_6 : Holds (lowerRank 146 6 ≤
    lastStep 8 (rankCut 146 6) 146 (155-146) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_6 : Holds (lowerRank 147 6 ≤
    lastStep 8 (rankCut 147 6) 147 (155-147) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_6 : Holds (lowerRank 148 6 ≤
    lastStep 8 (rankCut 148 6) 148 (155-148) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_6 : Holds (lowerRank 149 6 ≤
    lastStep 8 (rankCut 149 6) 149 (155-149) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_6 : Holds (lowerRank 150 6 ≤
    lastStep 8 (rankCut 150 6) 150 (155-150) (certified stages 6 (8-6))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_7 : Holds (lowerRank 143 7 ≤
    lastStep 8 (rankCut 143 7) 143 (155-143) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_7 : Holds (lowerRank 144 7 ≤
    lastStep 8 (rankCut 144 7) 144 (155-144) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_7 : Holds (lowerRank 145 7 ≤
    lastStep 8 (rankCut 145 7) 145 (155-145) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_7 : Holds (lowerRank 146 7 ≤
    lastStep 8 (rankCut 146 7) 146 (155-146) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_7 : Holds (lowerRank 147 7 ≤
    lastStep 8 (rankCut 147 7) 147 (155-147) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_7 : Holds (lowerRank 148 7 ≤
    lastStep 8 (rankCut 148 7) 148 (155-148) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_7 : Holds (lowerRank 149 7 ≤
    lastStep 8 (rankCut 149 7) 149 (155-149) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_7 : Holds (lowerRank 150 7 ≤
    lastStep 8 (rankCut 150 7) 150 (155-150) (certified stages 7 (8-7))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_143_8 : Holds (lowerRank 143 8 ≤
    lastStep 8 (rankCut 143 8) 143 (155-143) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_144_8 : Holds (lowerRank 144 8 ≤
    lastStep 8 (rankCut 144 8) 144 (155-144) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_145_8 : Holds (lowerRank 145 8 ≤
    lastStep 8 (rankCut 145 8) 145 (155-145) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_146_8 : Holds (lowerRank 146 8 ≤
    lastStep 8 (rankCut 146 8) 146 (155-146) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_147_8 : Holds (lowerRank 147 8 ≤
    lastStep 8 (rankCut 147 8) 147 (155-147) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_148_8 : Holds (lowerRank 148 8 ≤
    lastStep 8 (rankCut 148 8) 148 (155-148) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_149_8 : Holds (lowerRank 149 8 ≤
    lastStep 8 (rankCut 149 8) 149 (155-149) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def top_150_8 : Holds (lowerRank 150 8 ≤
    lastStep 8 (rankCut 150 8) 150 (155-150) (certified stages 8 (8-8))) := ⟨by decide +kernel⟩

theorem allTop (b r : ℕ) (bl : 143 ≤ b) (bh : b ≤ 150) (rl : 1 ≤ r) (rh : r ≤ 8) :
    lowerRank b r ≤ lastStep 8 (rankCut b r) b (155-b) (certified stages r (8-r)) := by
  interval_cases b
  · interval_cases r
    · exact top_143_1.out
    · exact top_143_2.out
    · exact top_143_3.out
    · exact top_143_4.out
    · exact top_143_5.out
    · exact top_143_6.out
    · exact top_143_7.out
    · exact top_143_8.out
  · interval_cases r
    · exact top_144_1.out
    · exact top_144_2.out
    · exact top_144_3.out
    · exact top_144_4.out
    · exact top_144_5.out
    · exact top_144_6.out
    · exact top_144_7.out
    · exact top_144_8.out
  · interval_cases r
    · exact top_145_1.out
    · exact top_145_2.out
    · exact top_145_3.out
    · exact top_145_4.out
    · exact top_145_5.out
    · exact top_145_6.out
    · exact top_145_7.out
    · exact top_145_8.out
  · interval_cases r
    · exact top_146_1.out
    · exact top_146_2.out
    · exact top_146_3.out
    · exact top_146_4.out
    · exact top_146_5.out
    · exact top_146_6.out
    · exact top_146_7.out
    · exact top_146_8.out
  · interval_cases r
    · exact top_147_1.out
    · exact top_147_2.out
    · exact top_147_3.out
    · exact top_147_4.out
    · exact top_147_5.out
    · exact top_147_6.out
    · exact top_147_7.out
    · exact top_147_8.out
  · interval_cases r
    · exact top_148_1.out
    · exact top_148_2.out
    · exact top_148_3.out
    · exact top_148_4.out
    · exact top_148_5.out
    · exact top_148_6.out
    · exact top_148_7.out
    · exact top_148_8.out
  · interval_cases r
    · exact top_149_1.out
    · exact top_149_2.out
    · exact top_149_3.out
    · exact top_149_4.out
    · exact top_149_5.out
    · exact top_149_6.out
    · exact top_149_7.out
    · exact top_149_8.out
  · interval_cases r
    · exact top_150_1.out
    · exact top_150_2.out
    · exact top_150_3.out
    · exact top_150_4.out
    · exact top_150_5.out
    · exact top_150_6.out
    · exact top_150_7.out
    · exact top_150_8.out

end OMA.SumDistinct9.TwoWidths
