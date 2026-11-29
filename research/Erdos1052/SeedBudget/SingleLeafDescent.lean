import SeedBudget.ComponentBranches
import SeedBudget.PureParent

namespace Erdos1052SeedBudget
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

private def oddQuotient (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + x * (x * oddQuotient x r - 1)

private theorem oddQuotient_pos (x r : ℕ) : 0 < oddQuotient x r := by
  cases r <;> simp [oddQuotient]

private theorem oddQuotient_identity {x : ℕ} (hx : 0 < x) (r : ℕ) :
    (x + 1) * oddQuotient x r = x^(2*r+1) + 1 := by
  induction r with
  | zero => simp [oddQuotient]
  | succ r ih =>
      let v := oddQuotient x r
      have pos : 0 < x * v := Nat.mul_pos hx (oddQuotient_pos x r)
      have add : (x*v-1)+1=x*v := by omega
      change (x+1)*(1+x*(x*v-1))=x^(2*(r+1)+1)+1
      rw [show 2*(r+1)+1=(2*r+1)+2 by omega, pow_add]
      change (x+1)*v=x^(2*r+1)+1 at ih
      nlinarith only [congrArg (fun y : ℕ => (x+1)*x*y) add,
        congrArg (fun y : ℕ => x^2*y) ih]

private theorem oddQuotient_odd {x : ℕ} (even : 2 ∣ x) (r : ℕ) :
    ¬2 ∣ oddQuotient x r := by
  cases r with
  | zero => simp [oddQuotient]
  | succ r =>
      have h := even.trans (dvd_mul_right x (x * oddQuotient x r - 1))
      change ¬2 ∣ 1+x*(x*oddQuotient x r-1)
      omega

private theorem oddQuotient_succ_large {x : ℕ} (hx : 2 ≤ x) (r : ℕ) :
    1 < oddQuotient x (r+1) := by
  have large : 2 ≤ x * oddQuotient x r := by nlinarith [oddQuotient_pos x r]
  change 1 < 1 + x * (x * oddQuotient x r - 1)
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))

/-- A free odd-multiplier layer has at least two distinct leaves. -/
theorem pure_layer_two_leaves {n u k w : ℕ} (hn : RegisteredNumber n)
    (hu : 3 ≤ u) (hk : 3 ≤ k) (ok : Odd k)
    (eqn : (2^u+1)*w=2^(u*k)+1) (dv : w ∣ 2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) : 2 ≤ (componentLeaves n w).card := by
  classical
  let x : ℕ := 2^u
  let S := seedComponent n w
  have hx : 2 ≤ x := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤u)
  have evenx : 2 ∣ x := dvd_pow_self 2 (by omega)
  have info := pure_layer_info hn hu (by omega : 2≤k) eqn dv free
  obtain ⟨r, kr⟩ := ok
  have rpos : 0 < r := by omega
  have eqw : w = oddQuotient x r := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    rw [oddQuotient_identity (by omega : 0<x), ←pow_mul, ←kr]
    exact eqn
  have wbig : 1 < w := by
    rw [eqw, show r=(r-1)+1 by omega]
    exact oddQuotient_succ_large hx _
  by_contra! small
  have bc := component_branch_count hn dv
  rw [free,zero_add] at bc
  have pos := cardFactors_pos_iff_one_lt.mpr wbig
  have one : (componentLeaves n w).card=1 := by omega
  obtain ⟨wp, chain⟩ := single_leaf_no_branch hn dv wbig free one
  have balance := seed_component_balance hn dv
  rw [free,pow_zero,mul_one] at balance
  have primes (q : ℕ) (mem : q ∈ S) : q.Prime :=
    (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 q (mem_filter.mp mem).1
  have takePrime {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
      (hit : q ∣ w*(∏ s ∈ S, (s+1))) : q ∈ S := by
    change q ∣ w*(∏ s ∈ seedComponent n w, (s+1)) at hit
    rw [balance] at hit
    rcases qp.dvd_mul.mp hit with h|h
    · exact (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h))).elim
    · obtain ⟨s,hs,qs⟩ := (qp.prime.dvd_finsetProd_iff id).mp h
      exact ((Nat.prime_dvd_prime_iff_eq qp (primes s hs)).mp qs) ▸ hs
  have descend {v b d : ℕ} (mem : v ∈ S) (odd : ¬2 ∣ d) (large : 1<d)
      (decompose : v+1=2^b*d) : d ∈ S := by
    have shape : successorOddPart v = d := by
      unfold successorOddPart
      rw [decompose]
      exact Nat.ordCompl_pow_mul_of_not_dvd b Nat.prime_two odd
    have dp : d.Prime := by
      have h := chain v mem
      rw [shape] at h
      exact h.resolve_left (by omega)
    have divides : d ∣ v+1 := decompose ▸ dvd_mul_left d _
    apply takePrime dp (fun e => odd (e ▸ dvd_refl _))
    have hprod : d ∣ ∏ s ∈ S, (s+1) := divides.trans (dvd_prod_of_mem (fun q : ℕ => q+1) mem)
    exact hprod.trans (dvd_mul_left (∏ s ∈ S, (s+1)) w)
  have w2 : w ≠ 2 := by
    intro e
    have odd := oddQuotient_odd evenx r
    rw [←eqw,e] at odd
    exact odd (dvd_refl _)
  have root : oddQuotient x r ∈ S := eqw ▸ takePrime wp w2 (dvd_mul_right _ _)
  have run (i : ℕ) (mem : oddQuotient x (i+1) ∈ S) {j : ℕ} (hj : 1≤j) (ju : j≤u) :
      1+2^j*(x*oddQuotient x i-1) ∈ S := by
    let d := x*oddQuotient x i-1
    have mulLarge : 2 ≤ x*oddQuotient x i := by nlinarith [oddQuotient_pos x i]
    have big : 0 < d := by dsimp [d]; omega
    apply Nat.decreasingInduction' (P:=fun j => 1+2^j*d ∈ S) (n:=u) _ ju
    · exact mem
    · intro j lt lower next
      have even : 2 ∣ 2^j*d := (dvd_pow_self 2 (by omega : j≠0)).trans (dvd_mul_right _ _)
      have large : 1 < 1+2^j*d := Nat.lt_add_of_pos_right (mul_pos (by positivity) big)
      apply descend next (by omega) large (b:=1)
      rw [pow_succ, pow_one]
      ring
  have prev (i : ℕ) (mem : oddQuotient x (i+2) ∈ S) : oddQuotient x (i+1) ∈ S := by
    have bottom := run (i+1) mem (by decide : 1≤1) (by omega)
    apply descend bottom (oddQuotient_odd evenx _) (oddQuotient_succ_large hx i) (b:=u+1)
    rw [pow_succ]
    change 1+2*(x*oddQuotient x (i+1)-1)+1=x*2*oddQuotient x (i+1)
    have pos : 0 < x*oddQuotient x (i+1) := Nat.mul_pos (by omega) (oddQuotient_pos _ _)
    rw [mul_comm x 2, mul_assoc]
    omega
  have cubic : oddQuotient x 1 ∈ S := by
    have aux (i : ℕ) : oddQuotient x (i+1) ∈ S → oddQuotient x 1 ∈ S := by
      induction i with
      | zero => exact id
      | succ i ih => exact fun h => ih (prev i h)
    exact aux (r-1) (by simpa only [Nat.sub_add_cancel rpos] using root)
  have cubicRun {j : ℕ} (jpos : 1≤j) (jle : j≤u) : 1+2^j*(x-1) ∈ S := by
    simpa only [oddQuotient, mul_one] using run 0 cubic jpos jle
  by_cases h4 : u=4
  · have term := cubicRun (j:=3) (by decide) (by omega)
    have hp := primes _ term
    norm_num [x,h4] at hp
  obtain ⟨e,d,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : u ≠ 0)
  by_cases hd : d=1
  · subst d
    simp only [mul_one] at form
    have e3 : 3≤e := by by_contra! h; interval_cases e <;> norm_num at form <;> omega
    have pay := dyadic_layer_positive hn e3 (k:=k) (by omega) (by rw [←form]; exact eqn) dv
    omega
  have d3 : 3 ≤ d := by obtain ⟨a,ha⟩ := odd; omega
  let h := 2^e
  have hp : 1 ≤ h := Nat.one_le_two_pow
  change u=h*d at form
  let j := 2*h-1
  have jpos : 1 ≤ j := by dsimp [j]; omega
  have js : j+1=2*h := by dsimp [j]; omega
  have le : j ≤ u := by have := Nat.mul_le_mul_left h d3; rw [form]; omega
  let t := 1+2^j*(x-1)
  have inside : t∈S := cubicRun jpos le
  have large := info.2.2.1 t inside
  have prime := primes t inside
  let q := (2^h+1).minFac
  have twoD : 2 ∣ 2^h := dvd_pow_self 2 (by omega)
  have qp : q.Prime := Nat.minFac_prime (by have := Nat.one_le_two_pow (n:=h); omega : 2^h+1 ≠ 1)
  have qd : q ∣ 2^h+1 := Nat.minFac_dvd _
  have q2 : q ≠ 2 := by intro e; rw [e] at qd; omega
  have qsmall : q ≤ x := by
    have qb := Nat.le_of_dvd (by positivity : 0 < 2^h+1) qd
    have he : h+1 ≤ h*d := by have := Nat.mul_le_mul_left h d3; omega
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h+1≤u)
    rw [pow_succ] at pw
    have := Nat.one_le_two_pow (n:=h)
    change q≤2^u
    omega
  have neg : (2:ZMod q)^h = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr qd
    push_cast at z
    linear_combination z
  have negu : (2:ZMod q)^u = -1 := by rw [form,pow_mul,neg,odd.neg_one_pow]
  have onePow : (2:ZMod q)^(j+1)=1 := by rw [js,mul_comm,pow_mul,neg]; norm_num
  have h0 : 1 ≤ 2^u := Nat.one_le_two_pow
  have z : ((2*t : ℕ) : ZMod q)=0 := by
    dsimp only [t,x]
    push_cast [Nat.cast_sub h0]
    rw [negu]
    rw [pow_succ] at onePow
    linear_combination -2*onePow
  have qd2 := (ZMod.natCast_eq_zero_iff _ _).mp z
  have hit := (qp.dvd_mul.mp qd2).resolve_left (fun s => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp s))
  have same := (Nat.prime_dvd_prime_iff_eq qp prime).mp hit
  change x<t at large
  omega

end Erdos1052SeedBudget
