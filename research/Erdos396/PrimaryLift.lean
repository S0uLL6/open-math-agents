module

public import PositiveRoots
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

private theorem adjust_unit {D P : ℕ} (co : D.Coprime P) (hp : 0<P) (b : ℕ) :
    ∃ k : ℕ, 0<k ∧ P∣b+D*k := by
  let z := Nat.chineseRemainder co 0 (b*(P-1))
  obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp z.property.1
  have shift := z.property.2.add_left b
  have value : b+b*(P-1)=P*b := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [Nat.succ_mul,Nat.mul_comm,add_comm]
  have ends : P∣b+(z:ℕ) := (shift.dvd_iff (dvd_refl _)).mpr (by rw [value]; exact dvd_mul_right _ _)
  rw [hj] at ends
  refine ⟨j+P,by omega,?_⟩
  rw [Nat.mul_add,←Nat.add_assoc]
  exact dvd_add ends (dvd_mul_left _ _)

/-- A simple power-map derivative lets any old primary divisor be kept
with its exact multiplicity while forcing a full block of carries in a
chosen parameter class modulo the square of that primary divisor. -/
theorem primary_repair_class {p e X R s : ℕ} (hp : p.Prime) (he : 0<e)
    (hX : s<X) (hit : p^e∣X-s) (unit : ¬p∣X*R) :
    ∃ a : ℕ, ∀ u : ℕ, 0<u → u≡a [MOD p^(e+e)] →
      (X*u^R-s).factorization p=e ∧ e≤(X*u^R-s).centralBinom.factorization p := by
  let P := p^e
  have pp : 0<P := pow_pos hp.pos e
  have co := (hp.coprime_iff_not_dvd.mpr unit).pow_left e
  obtain ⟨w,west⟩ := hit
  change X-s=P*w at west
  obtain ⟨k,kp,adjust⟩ := adjust_unit co.symm pp (w+1)
  let a := 1+P*k
  have ap : 1<a := by dsimp [a]; have := Nat.mul_pos pp kp;omega
  have root : a-1=P*k := by dsimp [a];omega
  have step := positive_root_step (s:=X) (h:=R) ap root
  refine ⟨a,?_⟩
  intro u up same
  have au := (same.pow R).mul_left X
  have ar : 0<a^R := pow_pos (by omega) _
  have ur : 0<u^R := pow_pos up _
  have xpa := Nat.le_mul_of_pos_right X ar
  have xpu := Nat.le_mul_of_pos_right X ur
  have first : X*(a^R-1)+X=X*a^R := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hsum : X*u^R≡X+P*(X*R*k) [MOD p^(e+e)] := by
    apply au.trans
    have eq := step.symm.add_right X
    rw [first,Nat.add_comm (p^e*_) X] at eq
    exact eq
  have withP := hsum.add_right P
  have low : X≥s := hX.le
  have summed : X+P*(X*R*k)+P = s+P*((w+1)+(X*R)*k) := by
    have xform : X=s+P*w := by omega
    calc
      _ = (s+P*w)+P*(X*R*k)+P := congrArg (fun n => n+P*(X*R*k)+P) xform
      _ = _ := by ring
  rw [summed] at withP
  have zero : p^(e+e)∣P*((w+1)+(X*R)*k) := by
    rw [pow_add]
    exact Nat.mul_dvd_mul_left P adjust
  have residual : X*u^R+P≡s [MOD p^(e+e)] := withP.trans
    (by simpa using zero.modEq_zero_nat.add_left s)
  have near := (Nat.modEq_iff_dvd' (show s≤X*u^R+P by omega)).mp residual.symm
  rw [show X*u^R+P-s=(X*u^R-s)+p^e*1 by dsimp only [P] at *;omega] at near
  exact negative_digit_block hp he (by decide) (by have := hp.two_le;omega)
    (by omega) near

/-- A full arithmetic progression repairs the prescribed old primary factors.
Only primes on the prescribed list divide the new parameter modulus. -/
theorem finite_primary_repair_progression (X R : ℕ) (S : Finset ℕ) (e site : ℕ→ℕ)
    (primes : ∀ p∈S, p.Prime ∧ 0<e p ∧ site p<X ∧ p^(e p)∣X-site p ∧ ¬p∣X*R) :
    ∃ a d : ℕ, 0<a ∧ 0<d ∧ (∀ p : ℕ, p.Prime → p∣d → p∈S) ∧
      ∀ t : ℕ, ∀ p∈S, (X*(a+d*t)^R-site p).factorization p=e p ∧
        e p≤(X*(a+d*t)^R-site p).centralBinom.factorization p := by
  classical
  have select (p : ℕ) (mem : p∈S) := by
    obtain ⟨prime,pos,small,hit,unit⟩ := primes p mem
    exact primary_repair_class prime pos small hit unit
  choose a success using select
  let f (p : ℕ) := if mem : p∈S then a p mem else 0
  let g (p : ℕ) := p^(e p+e p)
  have gp (p : ℕ) (mem : p∈S) : 0<g p := pow_pos (primes p mem).1.pos _
  have cop (p : ℕ) (mem : p∈S) (q : ℕ) (other : q∈S) (ne : p≠q) : (g p).Coprime (g q) :=
    (((Nat.coprime_primes (primes p mem).1 (primes q other).1).mpr ne).pow_left _).pow_right _
  let seed := Nat.chineseRemainderOfFinset f g S (fun p mem => (gp p mem).ne') cop
  let P := ∏ p∈S, g p
  have pp : 0<P := Finset.prod_pos gp
  refine ⟨seed.val+P,P,by omega,pp,?_,?_⟩
  · intro p prime hit
    obtain ⟨q,mem,visit⟩ := (prime.prime.dvd_finsetProd_iff _).mp hit
    have equal := (Nat.prime_dvd_prime_iff_eq prime (primes q mem).1).mp (prime.dvd_of_dvd_pow visit)
    exact equal ▸ mem
  · intro t p mem
    let u := seed.val+P+P*t
    have shift : g p∣P+P*t := dvd_add (Finset.dvd_prod_of_mem g mem)
      ((Finset.dvd_prod_of_mem g mem).trans (dvd_mul_right P t))
    have eq : u≡seed.val [MOD g p] := by
      simpa only [u,Nat.add_assoc,Nat.add_zero] using shift.modEq_zero_nat.add_left seed.val
    apply success p mem u (by dsimp only [u];omega)
    simpa [f,mem] using eq.trans (seed.property p mem)

/-- Repair any finite set of mutually distinct visiting primes at once in
a single dilation of the original common power parameter. -/
theorem finite_primary_repair (X R A : ℕ) (S : Finset ℕ) (e site : ℕ→ℕ)
    (primes : ∀ p∈S, p.Prime ∧ 0<e p ∧ site p<X ∧ p^(e p)∣X-site p ∧ ¬p∣X*R) :
    ∃ u>A, ∀ p∈S, (X*u^R-site p).factorization p=e p ∧
      e p≤(X*u^R-site p).centralBinom.factorization p := by
  obtain ⟨a,d,_,dp,_,success⟩ := finite_primary_repair_progression X R S e site primes
  have bound := Nat.le_mul_of_pos_left (A+1) dp
  exact ⟨a+d*(A+1),by omega,success (A+1)⟩

theorem all_old_repair_progression {X R L : ℕ} (hX : L<X) (rx : R∣X) :
    ∃ a d : ℕ, 0<a ∧ 0<d ∧
      (∀ p : ℕ, p.Prime → p∣d → L<p ∧ ∃ s : ℕ, 0<s ∧ s≤L ∧ p∣X-s) ∧
      ∀ t s : ℕ, 0<s → s≤L → ∀ p : ℕ, p.Prime → L<p → p∣X-s →
        (X*(a+d*t)^R-s).factorization p=(X-s).factorization p ∧
        (X-s).factorization p≤(X*(a+d*t)^R-s).centralBinom.factorization p := by
  classical
  let S := ((range L).biUnion (fun i => (X-(i+1)).primeFactors)).filter (fun p => L<p)
  let site (p : ℕ) := X%p
  let e (p : ℕ) := (X-site p).factorization p
  have smallmod {s p : ℕ} (hs : s≤L) (big : L<p) (hit : p∣X-s) : site p=s := by
    have form : X=(X-s)+s := (Nat.sub_add_cancel (by omega)).symm
    change X%p=s
    nth_rw 1 [form]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hit,Nat.zero_add,
      Nat.mod_eq_of_lt (hs.trans_lt big),Nat.mod_eq_of_lt (hs.trans_lt big)]
  have data (p : ℕ) (mem : p∈S) : p.Prime ∧ 0<e p ∧ site p<X ∧ p^(e p)∣X-site p ∧ ¬p∣X*R := by
    obtain ⟨all,big⟩ := Finset.mem_filter.mp mem
    obtain ⟨i,ix,visit⟩ := Finset.mem_biUnion.mp all
    have bound : i+1≤L := Finset.mem_range.mp ix
    have prime := Nat.prime_of_mem_primeFactors visit
    have hit := Nat.dvd_of_mem_primeFactors visit
    have loc := smallmod bound big hit
    have none : ¬p∣X := fun divides => by
      have zero := Nat.mod_eq_zero_of_dvd divides
      change X%p=i+1 at loc
      omega
    have unit : ¬p∣X*R := fun divides => (prime.dvd_mul.mp divides).elim none (fun pr => none (pr.trans rx))
    have ep : 0<e p := by
      dsimp only [e]
      rw [loc]
      exact (prime.dvd_iff_one_le_factorization (by omega : X-(i+1)≠0)).mp hit
    exact ⟨prime,ep,loc ▸ (by omega : i+1<X),Nat.ordProj_dvd _ _,unit⟩
  obtain ⟨a,d,ap,dp,only,success⟩ := finite_primary_repair_progression X R S e site data
  refine ⟨a,d,ap,dp,?_,?_⟩
  · intro p prime hit
    obtain ⟨all,big⟩ := Finset.mem_filter.mp (only p prime hit)
    obtain ⟨i,hi,visit⟩ := Finset.mem_biUnion.mp all
    exact ⟨big,i+1,Nat.succ_pos i,Finset.mem_range.mp hi,Nat.dvd_of_mem_primeFactors visit⟩
  intro t s hs hsL p hp big hit
  have loc := smallmod hsL big hit
  have mem : p∈S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s-1,Finset.mem_range.mpr (by omega),?_⟩,big⟩
    rw [show s-1+1=s by omega]
    exact Nat.mem_primeFactors.mpr ⟨hp,hit,by omega⟩
  simpa only [e,loc] using success t p mem

/-- Keep *all* old prime divisors above the length, including their
multiplicities, in the same sites and supply all of their required
central-binomial factors at a common new endpoint. -/
theorem repair_all_old_sites {X R L : ℕ} (hX : L<X) (rx : R∣X) (A : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L → ∀ p : ℕ, p.Prime → L<p → p∣X-s →
      (X*u^R-s).factorization p=(X-s).factorization p ∧
      (X-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  obtain ⟨a,d,_,dp,_,success⟩ := all_old_repair_progression hX rx
  have bound := Nat.le_mul_of_pos_left (A+1) dp
  exact ⟨a+d*(A+1),by omega,success (A+1)⟩

end Erdos396.LocalCarries
