module

public import CarryTransfer
public import PrimePairs

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- The positive root's first-order term controls the block of digits
following the first e zero positions. -/
theorem positive_root_step {p e k s v h : ℕ} (hv : 1<v) (root : v-1=p^e*k) :
    p^e*(s*h*k) ≡ s*(v^h-1) [MOD p^(e+e)] := by
  have data := sq_dvd_add_pow_sub_sub ((v:ℤ)-1) (1:ℤ) h
  rw [show (1:ℤ)+(v-1)=v by ring] at data
  simp only [one_pow,one_mul] at data
  have integral : ((v:ℤ)-1)^2∣(v:ℤ)^h-1-(h:ℤ)*((v:ℤ)-1) := by
    rw [show (v:ℤ)^h-1-(h:ℤ)*(v-1)=(v:ℤ)^h-((v:ℤ)-1)*h-1 by ring]
    exact data
  have linear : h*(v-1)≡v^h-1 [MOD (v-1)^2] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast [Nat.cast_sub (by omega : 1≤v),Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0<v))]
    exact integral
  have scaled := linear.mul_left s
  have base : p^(e+e)∣(v-1)^2 := by
    rw [pow_add,←pow_two]
    exact pow_dvd_pow_of_dvd (show p^e∣v-1 from ⟨k,root⟩) 2
  have eq : p^e*(s*h*k)=s*(h*(v-1)) := by rw [root];ring
  rw [eq]
  exact scaled.of_dvd base

/-- At positive roots a carry of the normalized cofactor at level i is
exactly a site carry at level e+i, for the entire range 1≤i≤e. -/
theorem shifted_carry_iff {p e i b m : ℕ} (up : i≤e)
    (near : p^e*b ≡ m [MOD p^(e+e)]) (hp : p.Prime) :
    (p^(e+i)≤m%p^(e+i)+m%p^(e+i)) ↔ p^i≤b%p^i+b%p^i := by
  have eq := near.of_dvd (pow_dvd_pow p (Nat.add_le_add_left up e))
  change (p^e*b)%p^(e+i)=m%p^(e+i) at eq
  rw [←eq,pow_add,Nat.mul_mod_mul_left,←Nat.mul_add]
  exact Nat.mul_le_mul_left_iff (pow_pos hp.pos e)

/-- All high carries already present in the first e digits of the root
cofactor are credited towards the site's required e carries. -/
theorem positive_root_carried_levels {p e k s v h : ℕ} (hp : p.Prime) (hv : 1<v)
    (root : v-1=p^e*k) :
    ((Ico 1 (e+1)).filter (fun i => p^i≤(s*h*k)%p^i+(s*h*k)%p^i)).card≤
      (s*(v^h-1)).centralBinom.factorization p := by
  let m := s*(v^h-1)
  let bound := max (2*e+1) (Nat.log p (m+m)+1)
  have loglt : Nat.log p (m+m)<bound := by dsimp only [bound];omega
  change _≤m.centralBinom.factorization p
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp loglt]
  apply Finset.card_le_card_of_injOn (fun i => e+i)
  · intro i hi
    obtain ⟨ran,carry⟩ := Finset.mem_filter.mp hi
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp ran
    have lev : e+i∈Ico 1 bound := Finset.mem_Ico.mpr ⟨by omega,by dsimp only [bound];omega⟩
    have modl := positive_root_step (p:=p) (e:=e) (s:=s) (h:=h) hv root
    exact Finset.mem_filter.mpr ⟨lev,(shifted_carry_iff (by omega : i≤e) modl hp).mpr carry⟩
  · intro i _ j _ eq
    exact Nat.add_left_cancel eq

/-- A prime absent from the central binomial at s(v^h−1) must put the
normalized positive-root quotient in the lower half modulo p. This test
only needs the root lift modulo p². -/
theorem failing_positive_root_lower_half {p k s v h : ℕ} (hp : p.Prime) (hv : 1<v)
    (root : v-1=p*k) (absent : ¬p∣(s*(v^h-1)).centralBinom) :
    2*((s*h*k)%p)<p := by
  have modl := positive_root_step (p:=p) (e:=1) (s:=s) (h:=h) hv (by simpa using root)
  by_contra! above
  have carry := (shifted_carry_iff (by decide : 1≤1) modl hp).mpr
    (by simpa [two_mul] using above)
  apply absent
  exact dvd_of_square_level_carry hp carry

/-- Choose the actual multiplicative order i of y mod p. Every candidate
with zero p-adic binomial valuation obeys a lower-half Fermat quotient
test using y^i, regardless of the parity of the order. -/
theorem failing_order_residue {s y r p : ℕ} (hp : p.Prime) (hy : 1<y) (hr : 0<r)
    (pr : ¬p∣r) (hit : p∣y^r-1) (absent : ¬p∣(s*(y^r-1)).centralBinom) :
    let i:=orderOf (y:ZMod p)
    2*((s*(r/i)*((y^i-1)/p))%p)<p := by
  obtain ⟨i,ipos,ir,_,order,_⟩ := primary_order_factor hp hy hr pr hit
  dsimp only
  rw [←order]
  have pow1 : (y:ZMod p)^i=1 := by rw [order]; exact pow_orderOf_eq_one _
  have yipos := Nat.one_lt_pow ipos.ne' hy
  have root0 : ((y^i-1:ℕ):ZMod p)=0 := by
    push_cast [Nat.cast_sub yipos.le]
    rw [pow1,sub_self]
  have root := (ZMod.natCast_eq_zero_iff _ _).mp root0
  have norm : y^i-1=p*((y^i-1)/p) := (Nat.mul_div_cancel' root).symm
  have power : (y^i)^(r/i)=y^r := by rw [←pow_mul,Nat.mul_div_cancel' ir]
  exact failing_positive_root_lower_half hp yipos norm (by rwa [power])

/-- At a negative root the same zero-valuation hypothesis puts the unit
cofactor in the opposite half modulo p. -/
theorem failing_negative_root_upper_half {p e k s v h : ℕ} (hp : p.Prime) (he : 0<e)
    (hv : 1<v) (hh : 0<h) (even : Even h) (root : v+1=p^e*k) (unit : ¬p∣s*h*k)
    (absent : ¬p∣(s*(v^h-1)).centralBinom) : p≤2*((s*h*k)%p) := by
  by_contra! lower
  let m := s*(v^h-1)
  have near := negative_root_step (s:=s) hv hh even root
  have hit := complementary_carry (e:=e) (i:=1) hp unit (by decide) (by omega) near
    (by simpa [two_mul] using lower)
  let bound := max (e+2) (Nat.log p (m+m)+1)
  have loglt : Nat.log p (m+m)<bound := by dsimp only [bound];omega
  apply absent
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero m)).mpr
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp loglt]
  apply Finset.card_pos.mpr
  exact ⟨e+1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp only [bound];omega⟩,hit⟩⟩

end Erdos396.LocalCarries
