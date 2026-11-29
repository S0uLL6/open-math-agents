module
public import ThirdCriterion
public import LeastDenominatorCriterion
public section

namespace Erdos242Egyptian

/-- All prime factors of n belong to the identity residue class modulo m. -/
@[expose] def PureFactors (n m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → q%m=1

theorem pure_factors_iff_all_divisors {n m : ℕ} (hn : 0<n) (hm : 1<m) :
    PureFactors n m ↔ ∀ d : ℕ, d ∣ n → d%m=1 := by
  constructor
  · intro hp d
    induction d using Nat.recOnMul with
    | zero => simp [hn.ne']
    | one => simp [Nat.mod_eq_of_lt hm]
    | prime p pp => exact hp p pp
    | mul a b ia ib =>
      intro hd
      rw [Nat.mul_mod,ia ((dvd_mul_right _ _).trans hd),ib ((dvd_mul_left _ _).trans hd)]
      simp [Nat.mod_eq_of_lt hm]
  · exact fun h q _ hd => h q hd

/-- These are the three successive smallest possible first denominators in the
remaining progression. -/
@[expose] def FirstThreeFail (k : ℕ) : Prop :=
    (¬∃ y z, Represents (1260*k+1) (252*k+1) y z) ∧
    (¬∃ y z, Represents (1260*k+1) (252*k+2) y z) ∧
    (¬∃ y z, Represents (1260*k+1) (252*k+3) y z)

/-- No primality assumption on the main affine form is built into the
two-factor profile. -/
@[expose] def PairedProfile (k : ℕ) : Prop :=
  PureFactors (252*k+1) 4 ∧ PureFactors (126*k+1) 9

theorem paired_failure_iff {k : ℕ} (hk : 0<k) (hp : (1260*k+1).Prime) :
    ((¬∃ y z, Represents (1260*k+1) (252*k+1) y z) ∧
     (¬∃ y z, Represents (1260*k+1) (252*k+2) y z)) ↔ PairedProfile k := by
  let p := 1260*k+1
  have h420 : p%420=1 := by dsimp [p]; omega
  have h9 : p%9=1 := by dsimp [p]; omega
  have h1 := least_denominator_iff hp (by omega) (Or.inl h420)
  have h2 := second_denominator_iff hp (by omega) (Or.inl h420)
  change (∃ y z, Represents p ((p+4)/5) y z) ↔ ∃ r : ℕ, r.Prime ∧ r∣(p+4)/5 ∧ r%4=3 at h1
  change (¬∃ y z, Represents p ((p+9)/5) y z) ↔ p%9=1 ∧ ∀ r : ℕ, r∣(p+9)/10 → r%9=1 at h2
  have x1 : (p+4)/5 = 252*k+1 := by dsimp [p]; omega
  have x2 : (p+9)/5 = 252*k+2 := by dsimp [p]; omega
  have w9 : (p+9)/10 = 126*k+1 := by dsimp [p]; omega
  rw [x1] at h1
  rw [x2,w9,h9,eq_self,true_and,← pure_factors_iff_all_divisors (by omega) (by decide)] at h2
  change ((¬∃ y z, Represents p (252*k+1) y z) ∧ _) ↔ _
  unfold PairedProfile
  rw [h1,h2]
  refine and_congr_left' ⟨?_,?_⟩
  · intro h q pr hd
    have hn3 : q%4≠3 := fun H => h ⟨q,pr,hd,H⟩
    have hn2 : ¬2∣q := fun H => by have := H.trans hd; omega
    omega
  · rintro h ⟨q,pr,hd,H⟩
    have := h q pr hd
    omega

/-- Exact simultaneous factorization test at all three first denominators and
the registered sieve. Each implication also holds in the reverse direction. -/
theorem joint_prime_factor_iff {k : ℕ} (hk : 0<k) (hp : (1260*k+1).Prime) :
    Sieve (1260*k+1) ∧ FirstThreeFail k ↔
    PureFactors (630*k+1) 5 ∧ PureFactors (252*k+1) 4 ∧
    PureFactors (126*k+1) 9 ∧ PureFactors (84*k+1) 14 := by
  let p := 1260*k+1
  have h420 : p%420=1 := by dsimp [p]; omega
  have hs := registered_half_sieve (Or.inl h420)
  have h3 := third_denominator_iff hp (by omega) h420
  have w5 : (p+1)/2 = 630*k+1 := by dsimp [p]; omega
  have x3 : (p+14)/5 = 252*k+3 := by dsimp [p]; omega
  have w14 : (p+14)/15 = 84*k+1 := by dsimp [p]; omega
  rw [w5, ← pure_factors_iff_all_divisors (by omega) (by decide)] at hs
  change (¬∃ y z, Represents p ((p+14)/5) y z) ↔ ∀ r : ℕ, r ∣ (p+14)/15 → r%14=1 at h3
  rw [x3,w14,← pure_factors_iff_all_divisors (by omega) (by decide)] at h3
  constructor
  · rintro ⟨h,h1,h2,hf⟩
    obtain ⟨u,v⟩ := (paired_failure_iff hk hp).mp ⟨h1,h2⟩
    exact ⟨hs.mp h,u,v,h3.mp hf⟩
  · rintro ⟨h5,h4,h9,h14⟩
    obtain ⟨u,v⟩ := (paired_failure_iff hk hp).mpr ⟨h4,h9⟩
    exact ⟨hs.mpr h5,u,v,h3.mpr h14⟩

/-- The four cofactors have pairwise disjoint prime support after the exact
factor tests. The only possible common prime before the tests is 13, shared
by the first and fourth affine forms. -/
theorem joint_cofactors_coprime {k : ℕ} (h5 : PureFactors (630*k+1) 5) :
    (630*k+1).Coprime (252*k+1) ∧ (630*k+1).Coprime (126*k+1) ∧
    (630*k+1).Coprime (84*k+1) ∧ (252*k+1).Coprime (126*k+1) ∧
    (252*k+1).Coprime (84*k+1) ∧ (126*k+1).Coprime (84*k+1) := by
  have cop {a b u v e : ℕ} (h : u*a=v*b+e)
      (exc : ∀ r : ℕ, r.Prime → r∣a → r∣e → False) : a.Coprime b := by
    by_contra hn
    obtain ⟨r,pr,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hx := dvd_mul_of_dvd_right ha u
    rw [h] at hx
    exact exc r pr ha ((Nat.dvd_add_right (dvd_mul_of_dvd_right hb v)).mp hx)
  have small {r n : ℕ} (pr : r.Prime) (nr : n.Prime) (hr : r∣n) : r=n :=
    (Nat.prime_dvd_prime_iff_eq pr nr).mp hr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply Nat.Coprime.symm
    apply cop (u:=5) (v:=2) (e:=3) (by ring)
    intro r pr hd hr
    have := small pr Nat.prime_three hr
    subst r
    omega
  · apply Nat.Coprime.symm
    apply cop (u:=5) (v:=1) (e:=4) (by ring)
    intro r pr hd hr
    have hh : r ∣ 2*2 := hr
    have h2 : r∣2 := (pr.dvd_mul.mp hh).elim id id
    have := small pr Nat.prime_two h2
    subst r
    omega
  · apply Nat.Coprime.symm
    apply cop (u:=15) (v:=2) (e:=13) (by ring)
    intro r pr hd hr
    have hh := small pr (by decide : Nat.Prime 13) hr
    subst r
    have hc : 13 ∣ 630*k+1 := by omega
    have := h5 13 (by decide) hc
    omega
  · apply Nat.Coprime.symm
    apply cop (u:=2) (v:=1) (e:=1) (by ring)
    exact fun _ pr _ => pr.not_dvd_one
  · apply Nat.Coprime.symm
    apply cop (u:=3) (v:=1) (e:=2) (by ring)
    intro r pr hd hr
    have := small pr Nat.prime_two hr
    subst r
    omega
  · apply Nat.Coprime.symm
    apply cop (u:=3) (v:=2) (e:=1) (by ring)
    exact fun _ pr _ => pr.not_dvd_one

#print axioms pure_factors_iff_all_divisors
#print axioms paired_failure_iff
#print axioms joint_prime_factor_iff
#print axioms joint_cofactors_coprime

end Erdos242Egyptian
