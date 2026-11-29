import research.Erdos835.Johnson.MixedSigns

/-! Intersections of signed vacancy trades detect disagreement with the
ambient Johnson distance. All statements concern the actual block sets. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1 (trade_trace)

/-- Side predicted by the parity of an ambient Johnson distance. -/
def distanceSide (start : Bool) (distance : ℕ) : Bool :=
  if Even distance then start else !start

def distanceErrors {α : Type*} [DecidableEq α] (Q : Finset (Finset α))
    (side : Finset α → Bool) (A : Finset α) : Finset (Finset α) :=
  Q.filter (fun B => side B ≠ distanceSide (side A) (A.card - (A ∩ B).card))

private theorem trace_excess {V : Type*} (R : Finset V) (side : V → Bool)
    (start : Bool) (n : ℕ)
    (h : ((R.filter (fun v => side v = true)).card : ℤ) -
      (R.filter (fun v => side v = false)).card =
      (-1 : ℤ)^n * (if start then 1 else -1)) :
    R.card = 1 + 2*(R.filter (fun v => side v ≠ distanceSide start n)).card := by
  have total : (R.filter (fun v => side v = true)).card +
      (R.filter (fun v => side v = false)).card = R.card := by
    simpa using R.card_filter_add_card_filter_not (fun v => side v = true)
  have sign : (-1 : ℤ)^n = if Even n then 1 else -1 := by
    by_cases he : Even n
    · simp [he,he.neg_one_pow]
    · simpa [he] using (Nat.not_even_iff_odd.mp he).neg_one_pow (α := ℤ)
  rw [sign] at h
  cases start <;> by_cases he : Even n <;> simp [distanceSide,he] at h ⊢ <;> omega

/-- Every intersection trace contributes exactly one more correct than
incorrect ambient-distance parity. Summing gives a root-independent count. -/
theorem distance_error_count {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) (Q : Finset (Finset (Ground k))) (side : Finset (Ground k) → Bool)
    (fam : BipartiteVacantFamily d l Q side) (A : Finset (Ground k)) (ha : A ∈ Q) :
    Q.card = 2^(k-1) + 2*(distanceErrors Q side A).card := by
  classical
  let F := Q.filter (fun B => side B = true)
  let G := Q.filter (fun B => side B = false)
  have rank (b : Bool) (B : Finset (Ground k)) (hb : B ∈ Q.filter (fun X => side X = b)) :
      B.card = k-1 := ((mem_vacantBlocks d l B).mp (fam.contained (mem_filter.mp hb).1)).1
  have bal (T : Finset (Ground k)) (hT : T.card = k-1-1) :
      (F.filter (T ⊆ ·)).card = (G.filter (T ⊆ ·)).card :=
    vacant_family_balance hk d hd l Q side fam T (by omega)
  have ra := ((mem_vacantBlocks d l A).mp (fam.contained ha)).1
  have fiber (I : Finset (Ground k)) (hI : I ∈ A.powerset) :
      (Q.filter (fun B => A ∩ B = I)).card =
        1 + 2*((distanceErrors Q side A).filter (fun B => A ∩ B = I)).card := by
    let R := Q.filter (fun B => A ∩ B = I)
    have convert (b : Bool) : (Q.filter (fun B => side B = b)).filter (fun B => A ∩ B = I) =
        R.filter (fun B => side B = b) := by
      ext B
      simp only [R,mem_filter]
      tauto
    have signed := trade_trace (rank true) (rank false) bal A I ra (mem_powerset.mp hI)
    rw [convert true,convert false] at signed
    have target : ((R.filter (fun B => side B = true)).card : ℤ) -
        (R.filter (fun B => side B = false)).card =
          (-1 : ℤ)^(k-1-I.card) * (if side A then 1 else -1) := by
      cases e : side A <;> simpa [mem_filter,ha,e] using signed
    have bad : (distanceErrors Q side A).filter (fun B => A ∩ B = I) =
        R.filter (fun B => side B ≠ distanceSide (side A) (k-1-I.card)) := by
      ext B
      by_cases he : A ∩ B = I <;> simp [distanceErrors,R,he,ra]
    rw [bad]
    exact trace_excess R side _ _ target
  have split (P : Finset (Finset (Ground k))) :
      ∑ I ∈ A.powerset, (P.filter (fun B => A ∩ B = I)).card = P.card := by
    simpa [mem_powerset] using sum_card_fiberwise_eq_card_filter P A.powerset (A ∩ ·)
  calc
    _ = ∑ I ∈ A.powerset, (Q.filter (fun B => A ∩ B = I)).card := (split Q).symm
    _ = ∑ I ∈ A.powerset, (1 + 2*((distanceErrors Q side A).filter (fun B => A ∩ B = I)).card) :=
      sum_congr rfl fiber
    _ = _ := by rw [sum_add_distrib, ← mul_sum, split, sum_const, card_powerset,ra]; simp

theorem minimum_distance_side {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) (Q : Finset (Finset (Ground k))) (side : Finset (Ground k) → Bool)
    (fam : BipartiteVacantFamily d l Q side) (minimal : Q.card = 2^(k-1))
    {A B : Finset (Ground k)} (ha : A ∈ Q) (hb : B ∈ Q) :
    side B = distanceSide (side A) (A.card-(A ∩ B).card) := by
  by_contra no
  have degree := distance_error_count hk d hd l Q side fam A ha
  have pos := card_pos.mpr (show (distanceErrors Q side A).Nonempty from ⟨B,mem_filter.mpr ⟨hb,no⟩⟩)
  omega

/-- Two minimum components automatically have constant relative signs on
their whole intersection without any global lift hypothesis. -/
theorem minimum_parallel_agreement {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l j : Fin (k+1)} {Q R : Finset (Finset (Ground k))} {s t : Finset (Ground k) → Bool}
    (q : BipartiteVacantFamily d l Q s) (r : BipartiteVacantFamily d j R t)
    (qm : Q.card = 2^(k-1)) (rm : R.card = 2^(k-1))
    {A B : Finset (Ground k)} (aq : A ∈ Q) (ar : A ∈ R) (bq : B ∈ Q) (br : B ∈ R) :
    (s A = t A ↔ s B = t B) := by
  rw [minimum_distance_side hk d hd _ _ _ q qm aq bq,
    minimum_distance_side hk d hd _ _ _ r rm ar br]
  by_cases he : Even (A.card-(A ∩ B).card) <;> simp [distanceSide,he]

/-- Opposite relative signs on two shared blocks mean that exactly one
component departs from the ambient Johnson parity on the ordered pair. -/
theorem parallel_agreement_iff_errors {α : Type*} [DecidableEq α]
    (Q R : Finset (Finset α)) (s t : Finset α → Bool) (A B : Finset α)
    (bq : B ∈ Q) (br : B ∈ R) :
    ((s A = t A) ↔ (s B = t B)) ↔
       (B ∈ distanceErrors Q s A ↔ B ∈ distanceErrors R t A) := by
  cases a : s A <;> cases b : s B <;> cases c : t A <;> cases z : t B <;>
    by_cases h : Even (A.card-(A ∩ B).card) <;> simp [distanceErrors,distanceSide,bq,br,a,b,c,z,h]

#print axioms distance_error_count
#print axioms minimum_distance_side
#print axioms minimum_parallel_agreement
#print axioms parallel_agreement_iff_errors

end Erdos835Links
