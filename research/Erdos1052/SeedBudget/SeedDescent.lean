import SeedBudget.EvenShape

namespace Erdos1052SeedBudget

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul sum_udiv_eq_sum_proper_add sum_udiv_eq_prod)

private noncomputable def unitarySum (m : ℕ) : ℕ :=
  ∏ p∈m.primeFactors, (1+p^m.factorization p)

private theorem perfect_iff_unitarySum {m : ℕ} (hm : m≠0) :
    Erdos1052.IsUnitaryPerfect m ↔ unitarySum m=2*m := by
  refine ⟨prod_eq_two_mul,?_⟩
  intro h
  have eq := (sum_udiv_eq_sum_proper_add hm).symm.trans (sum_udiv_eq_prod hm)
  change _=unitarySum m at eq
  exact ⟨by omega,Nat.pos_of_ne_zero hm⟩

private theorem unitarySum_mul {x y : ℕ} (x0 : x≠0) (y0 : y≠0) (cop : x.Coprime y) :
    unitarySum (x*y)=unitarySum x*unitarySum y := by
  have disj := Finset.disjoint_left.mp cop.disjoint_primeFactors
  unfold unitarySum
  rw [Nat.primeFactors_mul x0 y0,prod_union cop.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro q h
    have nd : ¬q∣y := fun d => disj h (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,d,y0⟩)
    simp [Nat.factorization_mul x0 y0,Nat.factorization_eq_zero_of_not_dvd nd]
  · apply prod_congr rfl
    intro q h
    have nd : ¬q∣x := fun d => disj (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,d,x0⟩) h
    simp [Nat.factorization_mul x0 y0,Nat.factorization_eq_zero_of_not_dvd nd]

private theorem unitarySum_prime_pow {p k : ℕ} (pp : p.Prime) (kp : 0<k) :
    unitarySum (p^k)=1+p^k := by
  simp [unitarySum,Nat.primeFactors_pow _ kp.ne',pp.primeFactors,pp.factorization_pow]

private theorem exponent_with_odd_part {e m : ℕ} (mp : m≠0) (nd : ¬2∣m) :
    padicValNat 2 (2^e*m)=e := by
  rw [←Nat.factorization_def _ Nat.prime_two,Nat.factorization_mul (by positivity) mp]
  simp [Nat.prime_two.factorization_pow,Nat.factorization_eq_zero_of_not_dvd nd]

/-- Remove a simple odd prime and lower the binary exponent whenever their
two abundances agree. The other odd prime powers retain their multiplicities. -/
theorem descend_single_prime {n a b k q : ℕ} (hn : RegisteredNumber n)
    (aform : padicValNat 2 n=a) (ak : a=b+k) (bp : 0<b)
    (prime : q.Prime) (q2 : q≠2) (q3 : q≠3) (div : q∣n)
    (transition : (2^a+1)*(q+1)=2^k*(2^b+1)*q) :
    ∃ m, n=2^k*q*m ∧ padicValNat 2 m=b ∧ Erdos1052.IsUnitaryPerfect m ∧
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) ∧ m.factorization 3=19 := by
  have n0 := hn.1.2.ne'
  obtain ⟨e,y,nd,ny⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 2 (by decide)
  have y0 : y≠0 := (mul_ne_zero_iff.mp (ny ▸ n0)).2
  have ea : e=a := by rw [←aform,ny,exponent_with_odd_part y0 nd]
  subst e
  have qy : q∣y := (prime.dvd_mul.mp (ny ▸ div)).resolve_left (fun h =>
    q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h)))
  obtain ⟨t,yt⟩ := qy
  have t0 : t≠0 := (mul_ne_zero_iff.mp (yt ▸ y0)).2
  have t2 : ¬2∣t := fun h => nd (h.trans (yt ▸ dvd_mul_left t q))
  have tq : ¬q∣t := by
    intro h
    have twice : q^2∣n := by
      rw [ny,yt,pow_two]
      exact (Nat.mul_dvd_mul_left q h).trans (dvd_mul_left _ _)
    exact q3 ((hn.2.1 q).mp ⟨prime,q2,twice⟩)
  let m := 2^b*t
  have m0 : m≠0 := mul_ne_zero (by positivity) t0
  have form : n=2^k*q*m := by rw [ny,yt,ak,pow_add]; dsimp [m]; ring
  have val : padicValNat 2 m=b := exponent_with_odd_part t0 t2
  have pt := unitarySum_mul prime.ne_zero t0 (prime.coprime_iff_not_dvd.mpr tq)
  have sq : unitarySum q=1+q := by simpa using unitarySum_prime_pow (k:=1) prime (by decide)
  have s2 (h : ℕ) (hp : 0<h) : unitarySum (2^h)=1+2^h := by
    simpa using unitarySum_prime_pow (k:=h) Nat.prime_two hp
  have sa := unitarySum_mul (pow_ne_zero a (by decide : (2:ℕ)≠0)) y0
    ((Nat.prime_two.coprime_iff_not_dvd.mpr nd).pow_left a)
  have sb := unitarySum_mul (pow_ne_zero b (by decide : (2:ℕ)≠0)) t0
    ((Nat.prime_two.coprime_iff_not_dvd.mpr t2).pow_left b)
  have pay := (perfect_iff_unitarySum n0).mp hn.1
  rw [ny,sa,yt,pt,sq,s2 _ (by omega)] at pay
  have eq : (2^k*q)*((1+2^b)*unitarySum t) = (2^k*q)*(2*m) := by
    calc
      _ = ((2^a+1)*(q+1))*unitarySum t := by rw [transition]; ring
      _ = (1+2^a)*((1+q)*unitarySum t) := by ring
      _ = _ := by rw [pay,ak,pow_add]; dsimp [m]; ring
  have perfect : Erdos1052.IsUnitaryPerfect m := by
    apply (perfect_iff_unitarySum m0).mpr
    change unitarySum (2^b*t)=_
    rw [sb,s2 _ bp]
    exact Nat.eq_of_mul_eq_mul_left (mul_pos (by positivity) prime.pos) eq
  have dm : m∣n := form ▸ dvd_mul_left _ _
  have three : m.factorization 3=19 := by
    have neq := hn.2.2.1
    rw [form,Nat.factorization_mul (mul_ne_zero (by positivity) prime.ne_zero) m0,
      Nat.factorization_mul (by positivity) prime.ne_zero] at neq
    simpa [Nat.prime_two.factorization_pow,prime.factorization,Ne.symm q3,q3] using neq
  refine ⟨m,form,val,perfect,?_,three⟩
  intro p
  constructor
  · rintro ⟨pr,h,d⟩
    exact (hn.2.1 p).mp ⟨pr,h,d.trans dm⟩
  · rintro rfl
    exact ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization m0).mpr (by omega)⟩

/-- A prime seed allows removal of that prime and a drop of one in the
exponent. A Wagstaff seed allows the same operation with a drop of two. -/
theorem descend_fermat_or_wagstaff {n b k q : ℕ} (hn : RegisteredNumber n)
    (form : padicValNat 2 n=b+k) (bp : 0<b) (qp : q.Prime) (q2 : q≠2) (q3 : q≠3)
    (case : (k=1 ∧ 2^(b+k)+1=q) ∨ (k=2 ∧ 2^(b+k)+1=3*q)) :
    ∃ m, n=2^k*q*m ∧ padicValNat 2 m=b ∧ Erdos1052.IsUnitaryPerfect m ∧
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) ∧ m.factorization 3=19 := by
  have hit : q∣2^(padicValNat 2 n)+1 := by
    rw [form]
    rcases case with ⟨_,h⟩|⟨_,h⟩
    · rw [h]
    · rw [h]; exact dvd_mul_left _ _
  have member : q∈seedRoots n := mem_erase.mpr ⟨q3,Nat.mem_primeFactors.mpr ⟨qp,hit,by positivity⟩⟩
  have div := Nat.dvd_of_mem_primeFactors (residual_prime_factor (seed_root_position hn member).1)
  apply descend_single_prime hn form rfl bp qp q2 q3 div
  rcases case with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [pow_add] at h ⊢
    norm_num at h ⊢
    nlinarith [congrArg (fun x : ℕ => x*(q+1)) h]
  · rw [pow_add] at h ⊢
    norm_num at h ⊢
    nlinarith [congrArg (fun x : ℕ => x*(q+1)) h]

end Erdos1052SeedBudget
