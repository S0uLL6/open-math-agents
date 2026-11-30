module
public import DoubleBlockers

public section
open Finset
namespace Erdos542Packing.SwapGrid
open SixthOptimum EvenSwap DoubleBlockers

/-- A collision between two multiples from the narrow strip stays on one
base denominator. The corresponding common multiplier is at most 21. -/
theorem strip_grid_collision {n d e u v : ℕ} (dp : 0<d) (ep : 0<e) (up : 0<u) (vp : 0<v)
    (ld : 21*d≤n) (hd : n<22*d) (le : 21*e≤n) (he : n<22*e)
    (clash : (u*d).lcm (v*e)≤n) : d=e ∧ u.lcm v≤21 := by
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left (u*d) (v*e)
  obtain ⟨l,hl⟩ := Nat.dvd_lcm_right (u*d) (v*e)
  let K := u*k
  let L := v*l
  have pos := Nat.lcm_pos (Nat.mul_pos up dp) (Nat.mul_pos vp ep)
  have dk : K*d=(u*d).lcm (v*e) := by dsimp [K]; rw [hk]; ring
  have el : L*e=(u*d).lcm (v*e) := by dsimp [L]; rw [hl]; ring
  have eq := dk.trans el.symm
  have kp : 0<K := by by_contra! h; simp [show K=0 by omega] at dk; omega
  have lp : 0<L := by by_contra! h; simp [show L=0 by omega] at el; omega
  have k21 : K≤21 := by
    by_contra! h
    have bound := Nat.mul_le_mul_right d h
    rw [dk] at bound
    omega
  have l21 : L≤21 := by
    by_contra! h
    have bound := Nat.mul_le_mul_right e h
    rw [el] at bound
    omega
  have kl : 21*K<22*L := (Nat.mul_lt_mul_right dp).mp (calc
    (21*K)*d = L*(21*e) := by calc
      _ = 21*(K*d) := by ring
      _ = 21*(L*e) := by rw [eq]
      _ = _ := by ring
    _ ≤ L*n := Nat.mul_le_mul_left L le
    _ < L*(22*d) := Nat.mul_lt_mul_of_pos_left hd lp
    _ = (22*L)*d := by ring)
  have lk : 21*L<22*K := (Nat.mul_lt_mul_right ep).mp (calc
    (21*L)*e = K*(21*d) := by calc
      _ = 21*(L*e) := by ring
      _ = 21*(K*d) := by rw [eq]
      _ = _ := by ring
    _ ≤ K*n := Nat.mul_le_mul_left K ld
    _ < K*(22*e) := Nat.mul_lt_mul_of_pos_left he kp
    _ = (22*K)*e := by ring)
  have same : K=L := by omega
  have de : d=e := Nat.mul_left_cancel kp (by rwa [←same] at eq)
  have common : u.lcm v∣K := Nat.lcm_dvd ⟨k,rfl⟩ (same ▸ show v∣L from ⟨l,rfl⟩)
  exact ⟨de,(Nat.le_of_dvd kp common).trans k21⟩

/-- The non-replaced denominators that conflict with at least one proposed swap. -/
@[expose] def swapNeighbors (n : ℕ) (A S : Finset ℕ) : Finset ℕ := by
  classical
  exact (A \ S.image (fun d => 2*d)).filter
    (fun e => ∃ d∈S, (5*d).lcm e≤n ∨ (7*d).lcm e≤n)

/-- Any subset of strip originals can make both replacements simultaneously
after paying the gain of the odd denominators that block those replacements. -/
theorem simultaneous_swap_cost {n : ℕ} {A S : Finset ℕ} (AD : A⊆positiveDomain n)
    (sep : separated n A) (maximal : (∑ a∈A,gain n a)=best n (positiveDomain n))
    (hs : ∀ d∈S, d%2=1 ∧ 2*d∈deepCore n A) :
    (∑ d∈S,(121/2520:ℚ)/d) ≤ ∑ e∈swapNeighbors n A S,gain n e := by
  classical
  let R2 := S.image (fun d => 2*d)
  let R5 := S.image (fun d => 5*d)
  let R7 := S.image (fun d => 7*d)
  let T := R5∪R7
  let K := A \ R2
  let C := K.filter (fun e => ∃ d∈S, (5*d).lcm e≤n ∨ (7*d).lcm e≤n)
  let U := K \ C
  have data (d : ℕ) (ds : d∈S) := even_swap_data AD (hs d ds).2
  have collision {d e u v : ℕ} (ds : d∈S) (es : e∈S) (up : 0<u) (vp : 0<v)
      (h : (u*d).lcm (v*e)≤n) : d=e ∧ u.lcm v≤21 := by
    obtain ⟨dp,ld,hd,_⟩ := data d ds
    obtain ⟨ep,le,he,_⟩ := data e es
    exact strip_grid_collision dp ep up vp ld hd le he h
  have cross {a b : ℕ} (a5 : a∈R5) (b7 : b∈R7) : n<a.lcm b := by
    obtain ⟨d,ds,rfl⟩ := mem_image.mp a5
    obtain ⟨e,es,rfl⟩ := mem_image.mp b7
    by_contra! bad
    exact (by decide : ¬(5:ℕ).lcm 7≤21) (collision ds es (by decide) (by decide) bad).2
  have sepT : separated n T := by
    intro a aa b ba ne
    rcases mem_union.mp aa with a5|a7 <;> rcases mem_union.mp ba with b5|b7
    · obtain ⟨d,ds,rfl⟩ := mem_image.mp a5
      obtain ⟨e,es,rfl⟩ := mem_image.mp b5
      by_contra! bad
      exact ne (by rw [(collision ds es (by decide) (by decide) bad).1])
    · exact cross a5 b7
    · rw [Nat.lcm_comm]
      exact cross b5 a7
    · obtain ⟨d,ds,rfl⟩ := mem_image.mp a7
      obtain ⟨e,es,rfl⟩ := mem_image.mp b7
      by_contra! bad
      exact ne (by rw [(collision ds es (by decide) (by decide) bad).1])
  have apart {a b : ℕ} (atT : a∈T) (bu : b∈U) : n<a.lcm b := by
    obtain ⟨bk,out⟩ := mem_sdiff.mp bu
    rcases mem_union.mp atT with a5|a7
    · obtain ⟨d,ds,rfl⟩ := mem_image.mp a5
      by_contra! bad
      exact out (mem_filter.mpr ⟨bk,d,ds,Or.inl bad⟩)
    · obtain ⟨d,ds,rfl⟩ := mem_image.mp a7
      by_contra! bad
      exact out (mem_filter.mpr ⟨bk,d,ds,Or.inr bad⟩)
  have UA : U⊆A := (sdiff_subset : U⊆K).trans sdiff_subset
  have TD : T⊆positiveDomain n := by
    intro a h
    rcases mem_union.mp h with a5|a7
    · obtain ⟨d,ds,rfl⟩ := mem_image.mp a5
      obtain ⟨dp,lo,hi,eligible⟩ := data d ds
      exact eligible _ (by omega) (by omega) (fourth_replacement_gain dp (hs d ds).1 lo hi).2
    · obtain ⟨d,ds,rfl⟩ := mem_image.mp a7
      obtain ⟨dp,lo,hi,eligible⟩ := data d ds
      exact eligible _ (by omega) (by omega) (replacement_gain dp (hs d ds).1 lo hi).2
  have sepBoth : separated n (T∪U) := by
    intro a aa b ba ne
    rcases mem_union.mp aa with atT|au <;> rcases mem_union.mp ba with btT|bu
    · exact sepT _ atT _ btT ne
    · exact apart atT bu
    · rw [Nat.lcm_comm]
      exact apart btT au
    · exact sep _ (UA au) _ (UA bu) ne
  have disjTU : Disjoint T U := by
    apply disjoint_left.mpr
    intro a atT au
    have l := apart atT au
    rw [Nat.lcm_self] at l
    exact l.not_ge (mem_Icc.mp (mem_filter.mp (TD atT)).1).2
  have disj57 : Disjoint R5 R7 := by
    apply disjoint_left.mpr
    intro a a5 a7
    have l := cross a5 a7
    rw [Nat.lcm_self] at l
    exact l.not_ge (mem_Icc.mp (mem_filter.mp (TD (mem_union_left _ a5))).1).2
  have R2A : R2⊆A := by
    intro a ha
    obtain ⟨d,ds,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (hs d ds).2).1
  have bound := best_upper (union_subset TD (UA.trans AD)) sepBoth
  rw [←maximal,sum_union disjTU] at bound
  have lhs : (∑ d∈S,(gain n (5*d)+gain n (7*d))) = ∑ a∈T,gain n a := by
    rw [show T=R5∪R7 by rfl,sum_union disj57,sum_add_distrib]
    congr 1 <;> (apply (sum_image (fun a _ b _ h => by omega)).symm)
  have rhs : (∑ d∈S,gain n (2*d)) = ∑ a∈R2,gain n a := by
    apply (sum_image (fun a _ b _ h => by omega)).symm
  have aSplit := sum_sdiff R2A (f:=gain n)
  have kSplit := sum_sdiff (filter_subset _ K : C⊆K) (f:=gain n)
  change (∑ a∈K,gain n a)+(∑ a∈R2,gain n a)=_ at aSplit
  change (∑ a∈U,gain n a)+(∑ a∈C,gain n a)=_ at kSplit
  have cost : (∑ d∈S,(gain n (5*d)+gain n (7*d)-gain n (2*d))) ≤ ∑ e∈C,gain n e := by
    rw [sum_sub_distrib,lhs,rhs]
    linarith
  apply le_trans (le_of_eq ?_) cost
  apply sum_congr rfl
  intro d ds
  obtain ⟨dp,lo,hi,_⟩ := data d ds
  have od := (hs d ds).1
  have q4 := (fourth_replacement_gain dp od lo hi).1
  have q3 := (replacement_gain dp od lo hi).1
  have four : gain n (5*d)=(1/6:ℚ)*(1/(5*d:ℕ)) := by
    have h := FourthLayer.fourth_gain (n:=n) (a:=5*d) (by omega) q4
    simpa only [gain,if_pos (Or.inl (by omega : (5*d)%2=1))] using h
  have three : gain n (7*d)=(1/6:ℚ)*(1/(7*d:ℕ)) :=
    ThirdLayer.odd_gain q3 (by omega)
  have orig := (SixthPruning.even_core_gain (by omega : 0<2*d) (by omega : 7*(2*d)≤n)
    (by omega) (mem_filter.mp (AD (mem_filter.mp (hs d ds).2).1)).2.2).2.2
  rw [four,three,orig]
  push_cast
  have dq : (0:ℚ)<d := by exact_mod_cast dp
  field_simp [dq.ne']
  ring

/-- A swap neighbor that carries positive gain is odd and lies below
the ninth cut, so the exchange bound depends only on the deep core. -/
theorem neighbors_deep {n : ℕ} {A S : Finset ℕ} (AD : A⊆positiveDomain n)
    (sep : separated n A) (hs : ∀ d∈S, d%2=1 ∧ 2*d∈deepCore n A)
    {e : ℕ} (en : e∈swapNeighbors n A S) : e∈deepCore n A ∧ e%2=1 ∧ 9*e≤n := by
  classical
  obtain ⟨h, d, ds, block⟩ := mem_filter.mp en
  obtain ⟨ea,out⟩ := mem_sdiff.mp h
  have eFacts := mem_filter.mp (AD ea)
  have ep := (mem_Icc.mp eFacts.1).1
  have eGain := eFacts.2.2
  obtain ⟨od,dm⟩ := hs d ds
  obtain ⟨dp,lo,hi,_⟩ := even_swap_data AD dm
  have dist : 2*d≠e := by
    intro eq
    exact out (mem_image.mpr ⟨d,ds,eq⟩)
  have old := sep _ (mem_filter.mp dm).1 _ ea dist
  have pair : e%2=1 ∧ 9*e≤n := by
    rcases block with b5|b7
    · obtain ⟨odd,deep,_,_⟩ := fourth_positive_blocker dp od ep lo hi old b5 eGain
      exact ⟨odd,deep⟩
    · obtain ⟨odd,deep,_⟩ := positive_blocker dp od ep lo hi old b7 eGain
      exact ⟨odd,by omega⟩
  exact ⟨mem_filter.mpr ⟨ea,by omega⟩,pair⟩

/-- All simultaneous-swap inequalities on the even part of a core. -/
@[expose] def swapsPaid (n : ℕ) (B : Finset ℕ) : Prop := ∀ S : Finset ℕ,
  (∀ d∈S, d%2=1 ∧ 2*d∈B) →
    (∑ d∈S,(121/2520:ℚ)/d) ≤ ∑ e∈swapNeighbors n B S,gain n e

theorem core_swaps_paid {n : ℕ} {A : Finset ℕ} (AD : A⊆positiveDomain n)
    (sep : separated n A) (maximal : (∑ a∈A,gain n a)=best n (positiveDomain n)) :
    swapsPaid n (deepCore n A) := by
  classical
  intro S hs
  have paid := simultaneous_swap_cost AD sep maximal hs
  have same : swapNeighbors n A S=swapNeighbors n (deepCore n A) S := by
    ext e
    constructor
    · intro en
      obtain ⟨h,against⟩ := mem_filter.mp en
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(neighbors_deep AD sep hs en).1,
        (mem_sdiff.mp h).2⟩,against⟩
    · intro en
      obtain ⟨h,against⟩ := mem_filter.mp en
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,
        (mem_sdiff.mp h).2⟩,against⟩
  rwa [same] at paid

/-- No optimizing core violates the simultaneous-swap inequalities.
They may be imposed along with the two local blockers. -/
@[expose] def paidCoreBound : Prop := ∀ (n : ℕ) (B : Finset ℕ), 1000000≤n →
  (∀ b∈B, 0<b ∧ 7*b≤n ∧ n<b*b ∧ 0<gain n b ∧ (b%2=1 ∨ 21*b≤2*n ∧ n/b=10)) →
  (1/1000:ℚ)<∑ b∈B.filter (fun b => b%2=1 ∧ 11*b≤n),(1:ℚ)/b →
  separated n B →
  (∀ d, d%2=1 → 2*d∈B → ∃ c∈B, ∃ e∈B,
    c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d ∧
    e%2=1 ∧ 9*e≤n ∧ e∣15*d ∧ (2*d).lcm e=30*d ∧ c.lcm e=105*d) →
  swapsPaid n B → score n B≤1

theorem large_registered_iff_paid_core :
    FourthCore.largeRegistered ↔ paidCoreBound := by
  let P (n : ℕ) (B : Finset ℕ) := (∀ d, d%2=1 → 2*d∈B → ∃ c∈B, ∃ e∈B,
      c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d ∧
      e%2=1 ∧ 9*e≤n ∧ e∣15*d ∧ (2*d).lcm e=30*d ∧ c.lcm e=105*d) ∧ swapsPaid n B
  have normalized (n : ℕ) (M : Finset ℕ) (MD : M⊆positiveDomain n) (sep : separated n M)
      (maximal : (∑ a∈M,gain n a)=best n (positiveDomain n)) : P n (deepCore n M) :=
    ⟨double_blockers_in_deep_core MD sep maximal,core_swaps_paid MD sep maximal⟩
  rw [large_registered_iff_refined_core P normalized]
  constructor
  · intro h n B hn shape mass sep pair paid
    exact h n B hn shape mass sep ⟨pair,paid⟩
  · intro h n B hn shape mass sep conditions
    exact h n B hn shape mass sep conditions.1 conditions.2

#print axioms strip_grid_collision
#print axioms simultaneous_swap_cost
#print axioms neighbors_deep
#print axioms core_swaps_paid
#print axioms large_registered_iff_paid_core

end Erdos542Packing.SwapGrid
