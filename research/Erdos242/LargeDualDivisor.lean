module
public import SmallGeneratorHits
public section

namespace Erdos242Egyptian

/-- A divisor q ≡ −1 modulo a dual modulus gives the exact first offset
⌊a/q⌋+1. In particular one large divisor is sufficient, whether or not
the remaining factors of B are smooth. -/
theorem large_dual_divisor {a r q : ℕ} (pp : (5*a+1).Prime) (hr : 0<r) (hq : 1<q) :
    let t := 5*r-1
    let B := t*a+r
    q∣B → t∣q+1 → ∃ y z, Represents (5*a+1) (a+(a/q+1)) y z := by
  intro t B dr hs
  obtain ⟨e,qe⟩ := dr
  obtain ⟨u,qu⟩ := hs
  have ht : 4*r≤t := by dsimp [t]; omega
  have hb : 0<B := by dsimp [B]; omega
  have ep : 0<e := Nat.pos_of_mul_pos_left (qe ▸ hb)
  have es : e<B := by rw [qe]; simpa using Nat.mul_lt_mul_of_pos_right hq ep
  have de : e∣B^2 := (show e∣B by rw [qe]; exact dvd_mul_left _ _).trans (dvd_pow_self _ (by decide : 2≠0))
  have eh : t∣B+e := ⟨u*e,by rw [qe]; nlinarith only [congrArg (fun v => v*e) qu]⟩
  obtain ⟨h,hp,_,hx,rep⟩ := offset_of_dual_factor pp hr es de eh
  change t*h=e+r at hx
  have expr : q*h=a+r*u := Nat.mul_left_cancel (by omega : 0<t) (by
    change t*a+r=q*e at qe
    nlinarith only [qe,congrArg (fun v => q*v) hx,congrArg (fun v => v*r) qu])
  have up : 0<u := by
    by_contra! H
    have zz : u=0 := by omega
    rw [zz,mul_zero] at qu
    omega
  have positive := Nat.mul_pos hr up
  have small : r*u<q := by
    nlinarith only [Nat.mul_le_mul_right u ht,qu,hq]
  have hsuc : h-1+1=h := by omega
  have floor : a/q=h-1 := Nat.div_eq_of_lt_le (by
    nlinarith only [congrArg (fun v => v*q) hsuc,expr,small]) (by
    rw [hsuc]
    nlinarith only [expr,positive])
  rwa [floor,hsuc]

/-- The unscaled form can be used directly for a prime q other than 5. -/
theorem prime_factor_of_tp_add_one {a r q : ℕ} (pp : (5*a+1).Prime) (hr : 0<r)
    (pr : q.Prime) (five : q≠5) (minus : 5*r-1∣q+1) (hd : q∣(5*r-1)*(5*a+1)+1) :
    ∃ y z, Represents (5*a+1) (a+(a/q+1)) y z := by
  have ht : 5*r-1+1=5*r := by omega
  have eq : (5*r-1)*(5*a+1)+1=5*((5*r-1)*a+r) := by nlinarith only [ht]
  rw [eq] at hd
  exact large_dual_divisor pp hr pr.one_lt ((pr.dvd_mul.mp hd).resolve_left (fun h =>
    five ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h))) minus

#print axioms large_dual_divisor
#print axioms prime_factor_of_tp_add_one

end Erdos242Egyptian
