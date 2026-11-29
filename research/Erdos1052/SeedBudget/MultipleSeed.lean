import SeedBudget.DescentCore

namespace Erdos1052SeedBudget

open Finset

private theorem seed_valuations {n : ℕ} (hn : RegisteredNumber n) :
    (2^(padicValNat 2 n)+1).factorization 3≤14 ∧
    ∀ q : ℕ, q≠2 → q≠3 → (2^(padicValNat 2 n)+1).factorization q≤1 := by
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨co,simple⟩ := balance_coordinates pr (fun h => ex 3 h (by decide)) bal
  refine ⟨by omega,?_⟩
  intro q q2 q3
  have eq := simple q q2 q3
  split at eq <;> omega

private theorem distinct_from_three {n z : ℕ} (hn : RegisteredNumber n)
    (hit : z∣2^(padicValNat 2 n)+1) (large : 3^14<z) :
    ∃ q : ℕ, q.Prime ∧ q≠3 ∧ q∣z := by
  have n0 : z≠0 := by omega
  by_contra! bad
  have sub : z.primeFactors⊆{3} := by
    intro q h
    by_contra out
    exact bad q (Nat.prime_of_mem_primeFactors h) (fun e => out (mem_singleton.mpr e)) (Nat.dvd_of_mem_primeFactors h)
  have vals := (Nat.factorization_le_iff_dvd n0 (Nat.succ_ne_zero _)).mpr hit
  have small := (vals 3).trans (seed_valuations hn).1
  have prod := Nat.prod_primeFactors_pow_factorization n0
  have le := Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => q^z.factorization q)
    sub (fun _ _ => Nat.zero_le _) (fun q h _ => by obtain rfl := mem_singleton.mp h; exact Nat.one_le_pow _ _ (by decide))
  rw [←prod,prod_singleton] at le
  exact (not_lt_of_ge (le.trans (Nat.pow_le_pow_right (by decide : 0<3) small))) large

private theorem roots_of_large_coprime_cells {n d e : ℕ} (hn : RegisteredNumber n)
    (age : 0<padicValNat 2 n) (eq : d*e=2^(padicValNat 2 n)+1)
    (dl : 3^14<d) (el : 3^14<e) : 2≤(seedRoots n).card := by
  have dh : d∣2^(padicValNat 2 n)+1 := eq ▸ dvd_mul_right _ _
  have eh : e∣2^(padicValNat 2 n)+1 := eq ▸ dvd_mul_left _ _
  obtain ⟨p,pp,p3,pd⟩ := distinct_from_three hn dh dl
  obtain ⟨q,qp,q3,qe⟩ := distinct_from_three hn eh el
  have root (r : ℕ) (pr : r.Prime) (r3 : r≠3) (h : r∣2^(padicValNat 2 n)+1) : r∈seedRoots n :=
    mem_erase.mpr ⟨r3,Nat.mem_primeFactors.mpr ⟨pr,h,by positivity⟩⟩
  have pm := root p pp p3 (pd.trans dh)
  have qm := root q qp q3 (qe.trans eh)
  by_contra! small
  have same := card_le_one.mp (by omega : (seedRoots n).card≤1) p pm q qm
  subst q
  have p2 : p≠2 := by
    rintro rfl
    have h := pd.trans dh
    have k := dvd_pow_self 2 age.ne'
    omega
  have sq : p^2∣2^(padicValNat 2 n)+1 := by rw [←eq,pow_two]; exact Nat.mul_dvd_mul pd qe
  have val := (pp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp sq
  change 2≤(2^(padicValNat 2 n)+1).factorization p at val
  have cap := (seed_valuations hn).2 p p2 p3
  omega

private theorem no_nine_outside_thirds {a : ℕ} (different : ¬3∣a) : ¬9∣2^a+1 := by
  intro hit
  let r := a%6
  have pow : (2:ZMod 9)^a = 2^r := by
    calc
      _ = (2:ZMod 9)^(a%6+6*(a/6)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 9)^6=1 by decide,one_pow,mul_one]
  have zero := (ZMod.natCast_eq_zero_iff _ 9).mpr hit
  push_cast at zero
  rw [pow] at zero
  have lo : r<6 := Nat.mod_lt _ (by decide)
  have no : r≠3 := by dsimp [r]; omega
  interval_cases r <;> contradiction

/-- Above an absolute cutoff, failure of the prime-seed descent ensures the
seed contains at least two distinct primes other than three. -/
theorem two_roots_of_no_step {n : ℕ} (hn : RegisteredNumber n) (age : 72≤padicValNat 2 n)
    (stop : ¬singlePrimeStep (padicValNat 2 n)) : 2≤(seedRoots n).card := by
  let a := padicValNat 2 n
  let z := 2^a+1
  have big : 3^14<z := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 23≤padicValNat 2 n)
    change 8388608≤2^a at h
    change 4782969<2^a+1
    omega
  by_cases three : 3∣a
  · obtain ⟨u,eq⟩ := three
    have min : 24≤u := by change 72≤a at age; omega
    let x := 2^u
    have huge : 16777216≤x := Nat.pow_le_pow_right (by decide : 0<2) min
    have growth : 2*x≤x^2 := by rw [pow_two,mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    apply roots_of_large_coprime_cells hn (by omega) (d:=x+1) (e:=x^2-x+1)
    · change _=2^a+1
      rw [eq,mul_comm 3,pow_mul]
      change _=x^3+1
      zify [show x≤x^2 by omega]
      ring
    · change 4782969<x+1; omega
    · change 4782969<x^2-x+1; omega
  · by_contra! small
    obtain ⟨q,qp,q3,qd⟩ := distinct_from_three hn (dvd_refl z) big
    have qseed : q∈seedRoots n := mem_erase.mpr ⟨q3,Nat.mem_primeFactors.mpr ⟨qp,qd,by positivity⟩⟩
    have one : seedRoots n={q} := by
      ext r
      constructor
      · intro h; exact mem_singleton.mpr (card_le_one.mp (by omega : (seedRoots n).card≤1) r h q qseed)
      · intro h; exact (mem_singleton.mp h) ▸ qseed
    have sq : Squarefree z := by
      apply (Nat.squarefree_iff_factorization_le_one (Nat.succ_ne_zero _)).mpr
      intro p
      by_cases p2 : p=2
      · subst p
        have d := dvd_pow_self 2 (by omega : padicValNat 2 n≠0)
        rw [Nat.factorization_eq_zero_of_not_dvd (by change ¬2∣2^(padicValNat 2 n)+1; omega)]
        decide
      by_cases p3 : p=3
      · subst p
        have no := no_nine_outside_thirds three
        by_contra! high
        change 1<z.factorization 3 at high
        exact no ((Nat.prime_three.pow_dvd_iff_le_factorization (n:=z) (Nat.succ_ne_zero _)).mpr high)
      · exact (seed_valuations hn).2 p p2 p3
    have prod := Nat.prod_primeFactors_of_squarefree sq
    change z.primeFactors.erase 3={q} at one
    apply stop
    refine ⟨q,qp,?_⟩
    by_cases m : 3∈z.primeFactors
    · right
      have form := Finset.prod_erase_mul (s:=z.primeFactors) (f:=fun p : ℕ => p) m
      rw [one,prod_singleton,prod] at form
      change z=3*q
      simpa [mul_comm] using form.symm
    · left
      rw [erase_eq_of_notMem m] at one
      rw [one,prod_singleton] at prod
      exact prod.symm

theorem exact_H3_iff_two_seed_roots :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card → padicValNat 2 n≤B := by
  constructor
  · intro sol
    obtain ⟨A,h⟩ := exact_H3_iff_registered_bound.mp sol
    exact ⟨A,fun n hn _ => h n hn⟩
  · rintro ⟨B,bound⟩
    apply exact_H3_iff_descent_core.mpr
    refine ⟨max B 71,fun n hn stop => ?_⟩
    by_cases age : 72≤padicValNat 2 n
    · exact (bound n hn (two_roots_of_no_step hn age stop)).trans (le_max_left _ _)
    · exact (show padicValNat 2 n≤71 by omega).trans (le_max_right _ _)

/-- At fixed interior count the exponent is bounded pointwise in both
branches, without imposing a condition on the other registered numbers. -/
theorem interior_uniform_bound (M : ℕ) : ∃ A : ℕ, ∀ n, RegisteredNumber n →
    (interiorFactors n).card≤M → padicValNat 2 n≤A := by
  classical
  obtain ⟨A,oddBound⟩ := odd_interior_bound M
  have each (e : ℕ) := interior_distinct_cofactor M 2 (2^e) (Nat.two_pow_pos e)
  choose cap bound using each
  let H := 2*startCut (2*M+43)
  refine ⟨max A ((range H).sup cap),?_⟩
  intro n hn mi
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have min := card_two_budget pr (fun h => ex 2 h (by decide)) bal
  obtain ⟨e,v,ov,form⟩ := Nat.exists_eq_two_pow_mul_odd (show padicValNat 2 n≠0 by omega)
  by_cases zero : e=0
  · rw [zero,pow_zero,one_mul] at form
    exact (oddBound n hn (form ▸ ov) mi).trans (le_max_left _ _)
  · have ep : 0<e := by omega
    have el := interior_dyadic_bound hn.1 hn.2.1 hn.2.2.1 mi (show 2^e∣padicValNat 2 n from ⟨v,form⟩)
    have emin : 2≤e := by rcases registered_even_split hn ep ov form with h|h <;> omega
    have vl := registered_even_cofactor_two hn (even_iff_two_dvd.mpr (dvd_pow_self 2 zero))
      (Nat.pow_le_pow_right (by decide : 0<2) emin) ov form
    exact (bound e n v hn form ov mi vl).trans
      ((le_sup (f:=cap) (mem_range.mpr el)).trans (le_max_right _ _))

theorem exact_H3_iff_two_root_interior :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ M : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        (interiorFactors n).card≤M := by
  constructor
  · intro sol
    obtain ⟨M,h⟩ := exact_H3_iff_interior_only.mp sol
    exact ⟨M,fun n hn _ => h n hn⟩
  · rintro ⟨M,h⟩
    obtain ⟨A,bound⟩ := interior_uniform_bound M
    exact exact_H3_iff_two_seed_roots.mpr ⟨A,fun n hn roots => bound n hn (h n hn roots)⟩

end Erdos1052SeedBudget
