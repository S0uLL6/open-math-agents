module

public import ReturnDensity

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- The bounded target test uses a direct integer square root and a bounded orbit. -/
def pairedSquareBy (d z : ℕ) : Prop :=
  ∃ i∈range (d+1), let n := step^[i] z; let s := (n/2).sqrt; s%2=1 ∧ n=2*s^2

instance (d z : ℕ) : Decidable (pairedSquareBy d z) := by
  unfold pairedSquareBy
  infer_instance

theorem paired_by_iff {d z : ℕ} : pairedSquareBy d z ↔
    ∃ i : ℕ, i≤d ∧ ∃ s : ℕ, s%2=1 ∧ step^[i] z=2*s^2 := by
  constructor
  · rintro ⟨i,hi,valid⟩
    exact ⟨i,by have := mem_range.mp hi; omega,_,valid⟩
  · rintro ⟨i,hi,s,odd,eq⟩
    refine ⟨i,mem_range.mpr (by omega),?_⟩
    simp only [eq,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.sqrt_eq',odd,true_and]

private theorem odd_square_of_even_step {x : ℕ} (odd : x%2=1) (even : step x%2=0) :
    ∃ s : ℕ, s%2=1 ∧ x=s^2 := by
  have tau : x.divisors.card%2=1 := by change (x+x.divisors.card)%2=0 at even; omega
  obtain ⟨s,eq⟩ := (low_divisor_shape x).1 tau
  have square : (s*s)%2=1 := by simpa only [eq,pow_two] using odd
  exact ⟨s,(odd_product_args square).1,eq⟩

private theorem odd_through_failed_prefix {a d : ℕ} (odd : a%2=1)
    (miss : ¬pairedSquareBy d (2*a)) (t : ℕ) (early : t≤d+1) :
    step^[t] a%2=1 ∧ step^[t] (2*a)=2*(step^[t] a) := by
  induction t with
  | zero => exact ⟨odd,rfl⟩
  | succ t ih =>
    obtain ⟨current,sync⟩ := ih (by omega)
    have next : step (step^[t] a)%2=1 := by
      by_contra! bad
      obtain ⟨s,so,eq⟩ := odd_square_of_even_step current (by omega)
      exact miss (paired_by_iff.mpr ⟨t,by omega,s,so,by rw [sync,eq]⟩)
    exact ⟨by rwa [iterate_succ_apply'],by simp only [iterate_succ_apply',sync,double_odd_step current]⟩

/-- A later source or a later four-divisible vertex certifies the preceding
source, with no computation beyond the two actual indices. -/
theorem later_signal_certifies_previous {a j k : ℕ} (later : j<k)
    (first : ReturnSource (step^[j] a)) (signal : step^[k] a%4=0 ∨ ReturnSource (step^[k] a)) :
    pairedSquareBy (k-(j+1)) (pairedSeed (step^[j] a)) := by
  by_contra miss
  let w := step^[j] a
  let y := step w
  let d := k-(j+1)
  have startEq : y=step^[j+1] a := (iterate_succ_apply' step j a).symm
  have here : step^[d] y=step^[k] a := by
    rw [startEq,←iterate_add_apply,show d+(j+1)=k by dsimp [d]; omega]
  have after : step^[d+1] y=step (step^[k] a) := by rw [iterate_succ_apply',here]
  have early := odd_through_failed_prefix (seed_is_odd first) miss d (by dsimp [d]; omega)
  have late := odd_through_failed_prefix (seed_is_odd first) miss (d+1) le_rfl
  by_cases odd : y%2=1
  · have norm : oddSeed w=y := by change (if y%2=1 then y else y/2)=y; rw [if_pos odd]
    have pre := early.1
    have post := late.1
    change step^[d] (oddSeed w)%2=1 at pre
    change step^[d+1] (oddSeed w)%2=1 at post
    rw [norm,here] at pre
    rw [norm,after] at post
    rcases signal with zero | ⟨zero,_⟩ | ⟨_,two⟩ <;> omega
  · have norm : 2*oddSeed w=y := by
      change 2*(if y%2=1 then y else y/2)=y
      rw [if_neg odd]
      omega
    obtain ⟨pre,sync⟩ := early
    change step^[d] (2*oddSeed w)=2*step^[d] (oddSeed w) at sync
    change step^[d] (oddSeed w)%2=1 at pre
    rw [norm,here] at sync
    rcases signal with zero | ⟨zero,_⟩ | ⟨od,_⟩ <;> omega

theorem next_source_certifies_previous {a j k : ℕ} (later : j<k)
    (first : ReturnSource (step^[j] a)) (second : ReturnSource (step^[k] a)) :
    pairedSquareBy (k-(j+1)) (pairedSeed (step^[j] a)) :=
  later_signal_certifies_previous later first (Or.inr second)

theorem failed_source_is_last {a j : ℕ} (gate : ReturnSource (step^[j] a))
    (miss : ¬HitsDoubledSquare (pairedSeed (step^[j] a))) :
    ∀ k : ℕ, j<k → ¬ReturnSource (step^[k] a) := by
  intro k later next
  obtain ⟨i,_,s,so,eq⟩ := paired_by_iff.mp (next_source_certifies_previous later gate next)
  exact miss ⟨i,s,so,eq⟩

theorem main_returns_iff_last_source :
    MainReturnsFour ↔ ∀ j : ℕ, ReturnSource (step^[j] 1) →
      (∀ k : ℕ, j<k → ¬ReturnSource (step^[k] 1)) →
      HitsDoubledSquare (pairedSeed (step^[j] 1)) := by
  rw [main_returns_iff_paired_square_tests]
  constructor
  · exact fun all j gate _ => all j gate
  · intro last j gate
    by_contra miss
    exact miss (last j gate (failed_source_is_last gate miss))

/-- A fresh four-divisible value comes either from twice an odd square or from
an odd square whose root has odd Ω. Both predicates concern the actual source. -/
def SquareEntrance (n : ℕ) : Prop :=
  ∃ s : ℕ, s%2=1 ∧ (n=2*s^2 ∨ (n=s^2 ∧ s.primeFactorsList.length%2=1))

theorem fresh_four_iff_entrance (n : ℕ) :
    (n%4≠0 ∧ step n%4=0) ↔ SquareEntrance n := by
  constructor
  · rintro ⟨outside,land⟩
    by_cases odd : n%2=1
    · obtain ⟨s,so,eq⟩ := odd_square_of_even_step odd (by omega)
      exact ⟨s,so,Or.inr ⟨eq,(odd_square_successor so).1.mp (eq ▸ land)⟩⟩
    · let u := n/2
      have pos : u%2=1 := by dsimp [u]; omega
      have twice : n=2*u := by dsimp [u]; omega
      have formula : step n=2*step u := by conv_lhs => rw [twice,double_odd_step pos]
      obtain ⟨s,so,eq⟩ := odd_square_of_even_step pos (by omega)
      exact ⟨s,so,Or.inl (by rw [twice,eq])⟩
  · rintro ⟨s,so,eq | ⟨eq,total⟩⟩
    · subst n
      have one := odd_square_residue so
      have so' : s^2%2=1 := by omega
      have arcs := odd_square_successor so
      have flip : step (s^2)%2=0 := by
        rcases Nat.mod_two_eq_zero_or_one s.primeFactorsList.length with h | h
        · have := arcs.2.mpr h; omega
        · have := arcs.1.mpr h; omega
      rw [double_odd_step so']
      omega
    · subst n
      have one := odd_square_residue so
      exact ⟨by omega,(odd_square_successor so).1.mpr total⟩

def entrancePoints (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => n%4≠0 ∧ step n%4=0

theorem square_entrance_count (X : ℕ) :
    (entrancePoints X).card≤X.sqrt+(X/2).sqrt := by
  let A := (Icc 1 X.sqrt).image (fun s : ℕ => s^2)
  let B := (Icc 1 (X/2).sqrt).image (fun s : ℕ => 2*s^2)
  have incl : entrancePoints X⊆A∪B := by
    intro n hn
    obtain ⟨range,valid⟩ := mem_filter.mp hn
    have bound := (mem_Icc.mp range).2
    obtain ⟨s,so,eq | ⟨eq,_⟩⟩ := (fresh_four_iff_entrance n).mp valid
    · apply mem_union_right _
      exact mem_image.mpr ⟨s,mem_Icc.mpr ⟨by omega,Nat.le_sqrt'.mpr (by omega)⟩,eq.symm⟩
    · apply mem_union_left _
      exact mem_image.mpr ⟨s,mem_Icc.mpr ⟨by omega,Nat.le_sqrt'.mpr (by omega)⟩,eq.symm⟩
  have ca : A.card≤X.sqrt := by simpa [A] using (card_image_le (s:=Icc 1 X.sqrt) (f:=fun s : ℕ=>s^2))
  have cb : B.card≤(X/2).sqrt := by
    simpa [B] using (card_image_le (s:=Icc 1 (X/2).sqrt) (f:=fun s : ℕ=>2*s^2))
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add ca cb))

/-- A criterion on one trajectory alone. Outside the option of an all-four tail,
infinitely many returns are equivalent to infinitely many hits on these quadratic families. -/
theorem four_recurrence_iff_entrances (a : ℕ) :
    (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ step^[k] a%4=0) ↔
      (∃ J : ℕ, ∀ k : ℕ, J≤k → step^[k] a%4=0) ∨
      (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ SquareEntrance (step^[k] a)) := by
  constructor
  · intro recur
    by_cases stay : ∃ J : ℕ, ∀ k : ℕ, J≤k → step^[k] a%4=0
    · exact Or.inl stay
    · push Not at stay
      right
      intro J
      obtain ⟨j,late,outside⟩ := stay J
      obtain ⟨k,after,four⟩ := recur j
      let P (t : ℕ) := step^[j+t] a%4=0
      have existsFour : ∃ t : ℕ, P t := ⟨k-j,by change step^[j+(k-j)] a%4=0; rwa [show j+(k-j)=k by omega]⟩
      let t := Nat.find existsFour
      have endAt : step^[j+t] a%4=0 := Nat.find_spec existsFour
      have tp : 0<t := by
        by_contra! zero
        have tz : t=0 := by omega
        exact outside (by simpa only [tz,Nat.add_zero] using endAt)
      have before : step^[j+(t-1)] a%4≠0 := by
        intro earlier
        have mi : t≤t-1 := Nat.find_min' existsFour earlier
        omega
      refine ⟨j+(t-1),by omega,(fresh_four_iff_entrance _).mp ⟨before,?_⟩⟩
      rw [←iterate_succ_apply' step (j+(t-1)) a,show (j+(t-1)).succ=j+t by omega]
      exact endAt
  · rintro (⟨j,stay⟩ | hits) J
    · exact ⟨max j J,le_max_right ..,stay _ (le_max_left ..)⟩
    · obtain ⟨k,late,entrance⟩ := hits J
      exact ⟨k+1,by omega,by rw [iterate_succ_apply']; exact ((fresh_four_iff_entrance _).mpr entrance).2⟩

theorem recurrence_transfers {a b : ℕ} (meet : Meets a b) (predicate : ℕ → Prop)
    (visits : ∀ J : ℕ, ∃ k : ℕ, J≤k ∧ predicate (step^[k] a)) :
    ∀ J : ℕ, ∃ l : ℕ, J≤l ∧ predicate (step^[l] b) := by
  obtain ⟨i,j,common⟩ := meet
  intro J
  obtain ⟨k,late,hit⟩ := visits (i+J)
  let d := k-i
  have eq : step^[d+j] b=step^[k] a := by
    rw [iterate_add_apply,←common,←iterate_add_apply,show d+i=k by dsimp [d]; omega]
  exact ⟨d+j,by dsimp [d]; omega,by rwa [eq]⟩

/-- If every even start joins the main orbit and that orbit stops returning,
each path started at a positive multiple of four supplies its own failed
arithmetic test at or beyond that starting value. -/
theorem missed_returns_force_unbounded_failed_seeds (even : EvenBasin) (miss : ¬MainReturnsFour)
    {a : ℕ} (positive : 0<a) (four : a%4=0) :
    ∃ j : ℕ, ReturnSource (step^[j] a) ∧ a≤pairedSeed (step^[j] a) ∧
      ¬HitsDoubledSquare (pairedSeed (step^[j] a)) := by
  classical
  have absent : ¬(∀ j : ℕ, ReturnSource (step^[j] a) → HitsDoubledSquare (pairedSeed (step^[j] a))) := by
    intro all
    have recur := (four_recurrence_iff_paired_tests (a:=a) ⟨0,four⟩).mpr all
    exact miss (recurrence_transfers (even a positive (by omega)) (fun n => n%4=0) recur)
  push Not at absent
  obtain ⟨j,gate,failed⟩ := absent
  have bound := iterate_lower positive j
  exact ⟨j,gate,(by omega : a≤step^[j] a).trans (paired_seed_ge_source _),failed⟩

/-- Uniform success beyond any one finite cutoff suffices. Finitely many
unresolved prospective seeds can be omitted entirely. -/
theorem registered_iff_cofinite_arithmetic_tests :
    (∀ n : ℕ, 200<n → Meets n 1) ↔ EvenBasin ∧
      ∃ B : ℕ, ∀ X : ℕ, ∀ z∈pairedSeedsBelow X, B≤z → HitsDoubledSquare z := by
  constructor
  · intro all
    obtain ⟨even,tests⟩ := registered_iff_even_and_sparse_seeds.mp all
    exact ⟨even,0,fun X z good _ => tests X z good⟩
  · rintro ⟨even,B,tests⟩
    apply registered_iff_even_and_four_returns.mpr
    refine ⟨even,?_⟩
    by_contra miss
    let a := 4*(B+1)
    have pos : 0<a := by dsimp [a]; omega
    obtain ⟨j,gate,far,failed⟩ :=
      missed_returns_force_unbounded_failed_seeds even miss pos (by dsimp [a]; omega)
    let w := step^[j] a
    have low : a+j≤w := iterate_lower pos _
    have member : pairedSeed w∈pairedSeedsBelow (pairedSeed w) :=
      mem_paired_seeds.mpr ⟨le_rfl,w,by omega,gate,rfl⟩
    exact failed (tests _ _ member ((show B≤a by dsimp [a]; omega).trans far))

#print axioms missed_returns_force_unbounded_failed_seeds
#print axioms registered_iff_cofinite_arithmetic_tests
#print axioms later_signal_certifies_previous
#print axioms next_source_certifies_previous
#print axioms failed_source_is_last
#print axioms main_returns_iff_last_source
#print axioms fresh_four_iff_entrance
#print axioms square_entrance_count
#print axioms four_recurrence_iff_entrances

end Erdos414.OrbitWidth
