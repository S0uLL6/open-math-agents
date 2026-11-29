module

public import FiniteMeetings
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

public section

open Finset Function

namespace Erdos414.OrbitWidth

private def shortDivisors (R x : ℕ) := (Icc 1 R).filter (· ∣ x)

private theorem complementary_divisors {x R : ℕ} (hx : x ≤ R*R) :
    x.divisors.card ≤ 2*(shortDivisors R x).card := by
  have sub : x.divisors ⊆ shortDivisors R x ∪ (shortDivisors R x).image (x / ·) := by
    intro d hd
    obtain ⟨dvdx, hpos⟩ := Nat.mem_divisors.mp hd
    by_cases h : d ≤ R
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvdx
        (Nat.pos_of_ne_zero hpos), h⟩, dvdx⟩)
    · have hdvd := Nat.div_dvd_of_dvd dvdx
      have hle : x/d ≤ R := Nat.div_le_of_le_mul (hx.trans (Nat.mul_le_mul_right R (by omega)))
      refine mem_union_right _ (mem_image.mpr ⟨x/d, ?_, Nat.div_div_self dvdx hpos⟩)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hpos), hle⟩, hdvd⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  have hh : ((shortDivisors R x).image (x / ·)).card ≤ (shortDivisors R x).card := card_image_le
  omega

private theorem step_le_add {x R : ℕ} (hx : x ≤ R*R) : step x ≤ x + 2*R := by
  have h := complementary_divisors hx
  have hh : (shortDivisors R x).card ≤ R := by
    simpa [shortDivisors] using
      (card_le_card (filter_subset (fun d : ℕ => d ∣ x) (Icc 1 R)))
  change x + x.divisors.card ≤ x + 2*R
  omega

/-- Number of multiples in a translated interval, independent of its left endpoint. -/
private theorem interval_multiples {L d A : ℕ} (hd : 0 < d) :
    ((Ico A (A+L)).filter (d ∣ ·)).card ≤ L/d+2 := by
  let tgt := Icc (A/d) (A/d + L/d + 1)
  have inj : ((Ico A (A+L)).filter (d ∣ ·)).card ≤ tgt.card := by
    apply card_le_card_of_injOn (· / d)
    · intro x hx
      have h := mem_Ico.mp (mem_filter.mp hx).1
      apply mem_Icc.mpr
      refine ⟨Nat.div_le_div_right h.1, (Nat.div_le_div_right h.2.le).trans ?_⟩
      rw [Nat.add_div hd]
      split <;> omega
    · intro x hx y hy he
      have hx' := Nat.div_mul_cancel (mem_filter.mp hx).2
      have hy' := Nat.div_mul_cancel (mem_filter.mp hy).2
      change x/d = y/d at he
      rw [he, hy'] at hx'
      exact hx'.symm
  have size : tgt.card = L/d+2 := by simp [tgt, Nat.card_Icc, Nat.add_assoc]
  exact size ▸ inj

private theorem short_mass {A B L R : ℕ} (hB : B ≤ A+L) (hsq : B ≤ R*R) :
    ∑ x ∈ Ico A B, x.divisors.card ≤
      2*((Nat.log 2 R+1)*L + 2*R) := by
  classical
  have rearrange :
      ∑ x ∈ Ico A B, (shortDivisors R x).card =
      ∑ d ∈ Icc 1 R, ((Ico A B).filter (d ∣ ·)).card := by
    simp only [shortDivisors, card_filter]
    rw [sum_comm]
  have hdiv : ∑ d ∈ Icc 1 R, L / d ≤ (Nat.log 2 R+1)*L := by
    apply le_trans _ (block_sum L (Nat.log 2 R+1))
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact mem_Ico.mpr ⟨(mem_Icc.mp hd).1,
        (mem_Icc.mp hd).2.trans_lt (Nat.lt_pow_succ_log_self (by decide) R)⟩
    · simp
  calc
    _ ≤ ∑ x ∈ Ico A B, 2*(shortDivisors R x).card := by
      apply sum_le_sum
      intro x hx
      exact complementary_divisors ((mem_Ico.mp hx).2.le.trans hsq)
    _ = 2*∑ d ∈ Icc 1 R, ((Ico A B).filter (d ∣ ·)).card := by
      rw [← mul_sum, rearrange]
    _ ≤ 2*∑ d ∈ Icc 1 R, (L/d+2) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro d hd
      apply le_trans _ (interval_multiples (A := A) (L := L) (mem_Icc.mp hd).1)
      apply card_le_card
      intro x hx
      obtain ⟨hx, hdvd⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le hB⟩, hdvd⟩
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [sum_add_distrib]
      simpa [Nat.mul_comm] using Nat.add_le_add_right hdiv (2*R)

private theorem local_cut_mass {N R : ℕ} (hsq : N+R ≤ R*R) :
    ∑ m ∈ Ico N (N+R), (sources m).card ≤
      R*(6*(Nat.log 2 R+1)+4) := by
  let T := Ico (N-2*R) (N+R)
  have sr {m : ℕ} (hm : m ∈ Ico N (N+R)) :
      sources m = T.filter (fun x => 1 ≤ x ∧ x ≤ m ∧ m < step x) := by
    ext x
    simp only [sources, mem_filter, mem_Icc, T, mem_Ico]
    have hm := mem_Ico.mp hm
    constructor
    · rintro ⟨⟨hx, hxm⟩, hmstep⟩
      have hb := step_le_add (R := R) ((hxm.trans hm.2.le).trans hsq)
      omega
    · omega
  have sums :
      ∑ m ∈ Ico N (N+R), (sources m).card ≤ ∑ x ∈ T, x.divisors.card := by
    calc
      _ = ∑ m ∈ Ico N (N+R), (T.filter (fun x => 1 ≤ x ∧ x ≤ m ∧ m < step x)).card :=
        sum_congr rfl (fun m hm => congrArg card (sr hm))
      _ = ∑ x ∈ T, ((Ico N (N+R)).filter (fun m => 1 ≤ x ∧ x ≤ m ∧ m < step x)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have sub : (Ico N (N+R)).filter (fun m => 1 ≤ x ∧ x ≤ m ∧ m < step x) ⊆ Ico x (step x) := by
          intro m hm
          exact mem_Ico.mpr (mem_filter.mp hm).2.2
        simpa [step] using card_le_card sub
  apply sums.trans
  have h := short_mass (A := N-2*R) (B := N+R) (L := 3*R) (R := R) (by omega) hsq
  calc
    _ ≤ _ := h
    _ = R*(6*(Nat.log 2 R+1)+4) := by
      ring

abbrev radius (N : ℕ) := Nat.sqrt N + 2

abbrev localWidth (N : ℕ) := 6*(Nat.log 2 (radius N)+1)+4

private theorem radius_sq (N : ℕ) : N + radius N ≤ radius N * radius N := by
  have hn := Nat.sqrt_le_add N
  simp only [radius, Nat.add_mul, Nat.mul_add]
  omega

/-- A cut with logarithmically many incoming edges lies within sqrt(N)+2 of every N. -/
theorem sparse_cut_near (N : ℕ) :
    ∃ m ∈ Ico N (N+radius N), (sources m).card ≤ localWidth N := by
  have mass := local_cut_mass (radius_sq N)
  apply exists_le_of_sum_le (s := Ico N (N+radius N)) (f := fun m => (sources m).card)
    (g := fun _ => localWidth N) ⟨N, mem_Ico.mpr ⟨le_rfl, by simp [radius]⟩⟩
  simpa [localWidth] using mass

/-- A pair from any sufficiently large family meets below N+floor(sqrt N)+2. -/
theorem pair_meets_near {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hbig : localWidth N < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ i j : ℕ,
      step^[i] a = step^[j] b ∧ step^[i] a < N+radius N ∧
      a+i < N+radius N ∧ b+j < N+radius N := by
  obtain ⟨m, hm, hsmall⟩ := sparse_cut_near N
  obtain ⟨index, hi⟩ := cut_map m
  have hsub : A ⊆ Icc 1 m := by
    intro a ha
    have h := mem_Icc.mp (hA ha)
    exact mem_Icc.mpr ⟨h.1, h.2.trans (mem_Ico.mp hm).1⟩
  have inside (a : ℕ) (ha : a ∈ A) : step^[index a] a < N+radius N := by
    have h := mem_Icc.mp (mem_filter.mp (hi a (hsub ha)).1).1
    exact h.2.trans_lt (mem_Ico.mp hm).2
  obtain ⟨a, ha, b, hb, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun a => step^[index a] a) (hsmall.trans_lt hbig) (fun a ha => (hi a (hsub ha)).1)
  exact ⟨a, ha, b, hb, hne, index a, index b, he, inside a ha,
    (hi a (hsub ha)).2.trans_lt (inside a ha), (hi b (hsub hb)).2.trans_lt (inside b hb)⟩

/-- A single y below the square-root horizon is reached by at least ceiling(|A|/localWidth N) starts. -/
theorem common_meeting_near {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hne : A.Nonempty) :
    ∃ y ∈ Ico 1 (N+radius N), ∃ B ⊆ A, A.card ≤ localWidth N * B.card ∧
      ∀ b ∈ B, ∃ i : ℕ, step^[i] b = y ∧ b+i ≤ y :=
  early_concentration hA hne (sparse_cut_near N)

/-- The registered tail problem is equivalent to coalescence of the sources at arbitrarily
large sparse cuts within these short windows. Each tested window needs one cut. -/
theorem registered_iff_sparse_frontiers :
    (∀ n : ℕ, 200 < n → Meets n 1) ↔
    (∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∃ m ∈ Ico N (N+radius N),
      (sources m).card ≤ localWidth N ∧ ∀ x ∈ sources m, ∀ y ∈ sources m, Meets x y) := by
  constructor
  · intro hall B
    let N := max 400 B
    obtain ⟨m, hm, hw⟩ := sparse_cut_near N
    refine ⟨N, le_max_right .., m, hm, hw, ?_⟩
    have large (x : ℕ) (hx : x ∈ sources m) : 200 < x := by
      have hsrc : m < x+x.divisors.card := (mem_filter.mp hx).2
      have hdiv := Nat.card_divisors_le_self x
      have hN : 400 ≤ N := le_max_left ..
      have hNm := (mem_Ico.mp hm).1
      omega
    intro x hx y hy
    exact orbitClass_eq_iff.mp ((orbitClass_eq_iff.mpr (hall x (large x hx))).trans
      (orbitClass_eq_iff.mpr (hall y (large y hy))).symm)
  · intro hfront n hn
    obtain ⟨N, hnN, m, hm, _, hmerge⟩ := hfront n
    obtain ⟨index, hi⟩ := cut_map m
    have hnm := hnN.trans (mem_Ico.mp hm).1
    have hs := hmerge (step^[index n] n) (hi n (mem_Icc.mpr ⟨by omega, hnm⟩)).1
      (step^[index 1] 1) (hi 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).1
    obtain ⟨i, j, he⟩ := hs
    exact ⟨i+index n, j+index 1, by simpa only [iterate_add_apply] using he⟩

#print axioms registered_iff_sparse_frontiers
#print axioms common_meeting_near
#print axioms sparse_cut_near
#print axioms pair_meets_near

end Erdos414.OrbitWidth
