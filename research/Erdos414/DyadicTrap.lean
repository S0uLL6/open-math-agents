module

public import FiniteRecoding

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- Szczupak's doubling formula on the odd part of the graph. -/
theorem double_odd_step {x : ℕ} (odd : x%2=1) : step (2*x)=2*step x := by
  have cop := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
  have two : (2:ℕ).divisors.card=2 := by decide
  simp only [step,cop.card_divisors_mul,two,Nat.mul_add]

def AlwaysOdd (a : ℕ) : Prop := ∀ k : ℕ, step^[k] a%2=1
def AlwaysTwo (a : ℕ) : Prop := ∀ k : ℕ, step^[k] a%4=2

theorem double_trapped_iterate {a : ℕ} (odd : AlwaysOdd a) (k : ℕ) :
    step^[k] (2*a)=2*(step^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',ih,double_odd_step (odd k)]

theorem double_trapped_iff (a : ℕ) : AlwaysTwo (2*a) ↔ AlwaysOdd a := by
  constructor
  · intro trapped k
    have walk (j : ℕ) : step^[j] (2*a)=2*(step^[j] a) ∧ step^[j] a%2=1 := by
      induction j with
      | zero =>
        have res := trapped 0
        change (2*a)%4=2 at res
        exact ⟨rfl,by change a%2=1; omega⟩
      | succ j ih =>
        have eq : step^[j+1] (2*a)=2*(step^[j+1] a) := by
          simp only [iterate_succ_apply',ih.1,double_odd_step ih.2]
        have res := trapped (j+1)
        rw [eq] at res
        exact ⟨eq,by omega⟩
    exact (walk k).2
  · intro trapped k
    rw [double_trapped_iterate trapped]
    have res := trapped k
    omega

theorem trapped_nonmeeting {a : ℕ} (trap : AlwaysOdd a) : ¬Meets a (2*a) := by
  rintro ⟨i,j,eq⟩
  have odd := trap i
  have even := (double_trapped_iff a).mpr trap j
  omega

theorem even_double_meeting_iff {a b : ℕ} (ha : AlwaysOdd a) (hb : AlwaysOdd b) :
    Meets (2*a) (2*b) ↔ Meets a b := by
  constructor
  · rintro ⟨i,j,eq⟩
    rw [double_trapped_iterate ha,double_trapped_iterate hb] at eq
    exact ⟨i,j,by omega⟩
  · rintro ⟨i,j,eq⟩
    exact ⟨i,j,by rw [double_trapped_iterate ha,double_trapped_iterate hb,eq]⟩

private theorem main_pair {a b : ℕ} (ha : Meets a 1) (hb : Meets b 1) : Meets a b :=
  orbitClass_eq_iff.mp ((orbitClass_eq_iff.mpr ha).trans (orbitClass_eq_iff.mpr hb).symm)

theorem full_excludes_odd_trap (all : ∀ n : ℕ, 200<n → Meets n 1) {a : ℕ} (positive : 0<a) :
    ¬AlwaysOdd a := fun trap => trapped_nonmeeting trap (main_pair (tail_positive all positive)
      (tail_positive all (show 0<2*a by omega)))

theorem full_excludes_double_trap (all : ∀ n : ℕ, 200<n → Meets n 1) (a : ℕ) :
    ¬AlwaysTwo a := by
  intro trapped
  have zero := trapped 0
  change a%4=2 at zero
  have decomp : 2*(a/2)=a := by omega
  have odd := (double_trapped_iff (a/2)).mp (by rw [decomp]; exact trapped)
  exact full_excludes_odd_trap all (show 0<a/2 by omega) odd

private theorem always_two_of_avoid_four {a : ℕ} (even : a%2=0)
    (avoid : ∀ k : ℕ, step^[k] a%4≠0) : AlwaysTwo a := by
  intro k
  induction k with
  | zero =>
    have h := avoid 0
    change a%4≠0 at h
    change a%4=2
    omega
  | succ k ih =>
    let x := step^[k] a
    have curr : x%4=2 := ih
    have odd : (x/2)%2=1 := by omega
    have eq : x=2*(x/2) := by omega
    have formula : step x=2*step (x/2) := by conv_lhs => rw [eq,double_odd_step odd]
    have bound := avoid (k+1)
    rw [iterate_succ_apply'] at bound ⊢
    change step x%4≠0 at bound
    change step x%4=2
    rw [formula] at bound ⊢
    omega

private theorem find_even_of_not_odd {a : ℕ} (absent : ¬AlwaysOdd a) :
    ∃ k : ℕ, step^[k] a%2=0 := by
  by_contra! none
  exact absent (fun k=>by have h := none k; omega)

/-- Full coalescence forces visits to multiples of four arbitrarily far along
*every* positive orbit. This uses doubling as well as parity. -/
theorem full_forces_four_recurrence (all : ∀ n : ℕ, 200<n → Meets n 1)
    {a : ℕ} (positive : 0<a) (J : ℕ) :
    ∃ k : ℕ, J≤k ∧ step^[k] a%4=0 := by
  let z := step^[J] a
  have low : a+J≤z := iterate_lower positive _
  obtain ⟨u,even⟩ := find_even_of_not_odd (full_excludes_odd_trap all (show 0<z by omega))
  let y := step^[u] z
  have exit : ∃ v : ℕ, step^[v] y%4=0 := by
    by_contra! none
    exact full_excludes_double_trap all y (always_two_of_avoid_four even none)
  obtain ⟨v,yes⟩ := exit
  exact ⟨v+u+J,by omega,by simpa only [iterate_add_apply] using yes⟩

/-- A persistent two-mod-four orbit transmits that eventual residue to each
componentmate, beginning at the actual meeting. -/
theorem two_tail_of_meeting {a b : ℕ} (always : AlwaysTwo a) (meet : Meets a b) :
    ∃ J : ℕ, ∀ k : ℕ, J≤k → step^[k] b%4=2 := by
  obtain ⟨i,j,eq⟩ := meet
  refine ⟨j,?_⟩
  intro k high
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le high
  have res := always (d+i)
  rw [iterate_add_apply,eq,←iterate_add_apply] at res
  simpa only [Nat.add_comm d j] using res

def EvenBasin : Prop := ∀ a : ℕ, 0<a → a%2=0 → Meets a 1
def FourBasin : Prop := ∀ a : ℕ, 0<a → a%4=0 → Meets a 1
def MainReturnsFour : Prop := ∀ J : ℕ, ∃ k : ℕ, J≤k ∧ step^[k] 1%4=0
def OddEscape : Prop := ∀ a : ℕ, 0<a → a%2=1 → ∃ k : ℕ, step^[k] a%2=0

private theorem outside_even_stays_odd (even : EvenBasin) {a : ℕ} (positive : 0<a)
    (miss : ¬Meets a 1) : AlwaysOdd a := by
  intro k
  by_contra! other
  have low := iterate_lower positive k
  exact miss ((invariant_iterate basin_invariant positive k).mp
    (even (step^[k] a) (by omega) (by omega)))

/-- If all positive even starts join 1, every two missing positive starts belong
to one exceptional component. Its doubles comprise a tail of the main component. -/
theorem even_basin_unique_exception (even : EvenBasin) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (ma : ¬Meets a 1) (mb : ¬Meets b 1) : Meets a b :=
  (even_double_meeting_iff (outside_even_stays_odd even ha ma) (outside_even_stays_odd even hb mb)).mp
    (main_pair (even (2*a) (by omega) (by omega)) (even (2*b) (by omega) (by omega)))

theorem registered_iff_even_and_four_returns :
    (∀ n : ℕ, 200<n → Meets n 1) ↔ EvenBasin ∧ MainReturnsFour := by
  constructor
  · intro all
    exact ⟨fun _ ha _ => tail_positive all ha,fun J => full_forces_four_recurrence all (by decide) J⟩
  · rintro ⟨even,returns⟩ n hn
    by_contra miss
    have odd := outside_even_stays_odd even (show 0<n by omega) miss
    obtain ⟨J,tail⟩ := two_tail_of_meeting ((double_trapped_iff _).mpr odd)
      (even (2*n) (by omega) (by omega))
    obtain ⟨k,high,four⟩ := returns J
    have two := tail k high
    omega

theorem registered_iff_four_and_odd_escape :
    (∀ n : ℕ, 200<n → Meets n 1) ↔ FourBasin ∧ OddEscape := by
  constructor
  · intro all
    exact ⟨fun _ ha _ => tail_positive all ha,
      fun _ ha _ => find_even_of_not_odd (full_excludes_odd_trap all ha)⟩
  · rintro ⟨four,escape⟩ a ha
    have positive : 0<a := by omega
    have hit (n : ℕ) (hn : 0<n) : ∃ k : ℕ, step^[k] n%2=0 := by
      by_cases e : n%2=0
      · exact ⟨0,e⟩
      · exact escape n hn (by omega)
    obtain ⟨k,even⟩ := hit a positive
    let b := step^[k] a
    have low : a+k≤b := iterate_lower positive _
    have toFour : ∃ j : ℕ, step^[j] b%4=0 := by
      by_contra! avoid
      have doubled := always_two_of_avoid_four even avoid
      have two := doubled 0
      change b%4=2 at two
      have eq : 2*(b/2)=b := by omega
      have odd := (double_trapped_iff (b/2)).mp (by rw [eq]; exact doubled)
      obtain ⟨j,jEven⟩ := hit (b/2) (by omega)
      have jOdd := odd j
      omega
    obtain ⟨j,z4⟩ := toFour
    have low' := iterate_lower (show 0<b by omega) j
    exact (invariant_iterate basin_invariant positive k).mp
      ((invariant_iterate basin_invariant (show 0<b by omega) j).mp (four _ (by omega) z4))

private theorem finite_double_at {a k : ℕ} (odd : ∀ t : ℕ, t<k → step^[t] a%2=1) :
    step^[k] (2*a)=2*(step^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have before := ih (fun t lt => odd t (by omega))
    simp only [iterate_succ_apply',before,double_odd_step (odd k (by omega))]

/-- After the doubled orbit meets the main orbit, its next known multiple of four
certifies a bounded first even value for the original orbit. -/
theorem even_exit_before_main_return {a i j l : ℕ} (positive : 0<a)
    (meeting : step^[i] (2*a)=step^[j] 1) (later : j≤l) (four : step^[l] 1%4=0) :
    ∃ k : ℕ, k≤l-j+i ∧ step^[k] a%2=0 ∧ 2*step^[k] a≤step^[l] 1 := by
  let K := l-j+i
  have endEq : step^[K] (2*a)=step^[l] 1 := by
    dsimp only [K]
    rw [iterate_add_apply,meeting,←iterate_add_apply,show l-j+j=l by omega]
  have someEven : ∃ k : ℕ, k≤K ∧ step^[k] a%2=0 := by
    by_contra! none
    have sync := finite_double_at (a:=a) (k:=K) (fun t ht => by have := none t ht.le; omega)
    have div := four
    rw [←endEq,sync] at div
    have last := none K le_rfl
    omega
  let k := Nat.find someEven
  obtain ⟨early,even⟩ : k≤K ∧ step^[k] a%2=0 := Nat.find_spec someEven
  have sync := finite_double_at (a:=a) (k:=k) (fun t ht => by
    by_contra! notOdd
    have before : k≤t := Nat.find_min' someEven ⟨by omega,by omega⟩
    omega)
  have size := (strictly_advances (show 0<2*a by omega)).monotone early
  change step^[k] (2*a)≤step^[K] (2*a) at size
  rw [sync,endEq] at size
  exact ⟨k,early,even,size⟩

/-- If all even starts up to half of a four-divisible main vertex w have merged
by w, then all starts through w/4 have merged by the same vertex bound. -/
theorem four_return_even_certificate {l : ℕ} (four : step^[l] 1%4=0)
    (cover : ∀ x : ℕ, 0<x → 2*x≤step^[l] 1 → x%2=0 → reachesOneBy (step^[l] 1) x)
    {a : ℕ} (positive : 0<a) (low : 4*a≤step^[l] 1) : reachesOneBy (step^[l] 1) a := by
  obtain ⟨i,_,j,_,meeting,bound⟩ := cover (2*a) (by omega) (by omega) (by omega)
  have later : j≤l := (strictly_advances (by decide : 0<1)).le_iff_le.mp (meeting ▸ bound)
  obtain ⟨k,_,even,small⟩ := even_exit_before_main_return positive meeting later four
  have height := iterate_lower positive k
  exact back_from_iterate positive k (cover _ (by omega) small even)

#print axioms even_exit_before_main_return
#print axioms four_return_even_certificate
#print axioms full_forces_four_recurrence
#print axioms even_double_meeting_iff
#print axioms even_basin_unique_exception
#print axioms registered_iff_even_and_four_returns
#print axioms registered_iff_four_and_odd_escape

end Erdos414.OrbitWidth
