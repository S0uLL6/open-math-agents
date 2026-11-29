module
public import JointFactors
public import GeneralCriterion
public import Mathlib.Data.Nat.ModEq
public section

namespace Erdos242Egyptian

/-- Two finite tests on the divisors of b² and the units modulo m. -/
@[expose] def WindowTable (b m : ℕ) : Prop :=
  (∀ t : Fin (b^2+1), t.val ∣ b^2 → (b+t.val)%m ≠ 0) ∧
  (∀ r : Fin m, r.val.Coprime m → r.val≠1 →
    ∃ t : Fin (b^2+1), ∃ j : Fin 3, t.val∣b^2 ∧ (b+t.val*r.val^j.val)%m=0)

theorem small_window_tables : WindowTable 1 4 ∧ WindowTable 2 9 ∧ WindowTable 3 14 := by
  unfold WindowTable
  decide +kernel

/-- Primality of the original denominator is unnecessary. If px=bW and px
lies in the residue b modulo m, the whole factor profile is on W, including
all factors inherited from a potentially composite p. -/
theorem whole_window_iff {p x m b W : ℕ} (ht : WindowTable b m) (hm : 3≤m)
    (hp : m<p) (hx : 0<x) (hb : 0<b) (hw : 0<W) (h5 : 5*x=p+m)
    (hf : p*x=b*W) (ha : p*x ≡ b [MOD m]) (hcop : b.Coprime m) :
    (¬∃ y z, Represents p x y z) ↔ PureFactors W m := by
  have cop : m.Coprime (p*x) := Nat.Coprime.symm (ha.gcd_eq.trans hcop)
  rw [coprime_factor_iff hm hp hx h5 cop]
  constructor
  · intro hn r pr hd
    by_contra hne
    let a : Fin m := ⟨r%m,Nat.mod_lt _ (by omega)⟩
    have hrd : r∣p*x := by rw [hf]; exact dvd_mul_of_dvd_right hd _
    have hcr : r.Coprime m := (cop.coprime_dvd_right hrd).symm
    have hca : a.val.Coprime m := (Nat.mod_modEq r m).gcd_eq.trans hcr
    obtain ⟨t,j,hdt,hh⟩ := ht.2 a hca hne
    have hj : j.val≤2 := by have := j.isLt; omega
    have hD : t.val*r^j.val ∣ (p*x)^2 := by
      rw [hf,mul_pow]
      exact Nat.mul_dvd_mul hdt ((pow_dvd_pow r hj).trans (pow_dvd_pow_of_dvd hd 2))
    have hmod : p*x+t.val*r^j.val ≡ b+t.val*a.val^j.val [MOD m] :=
      ha.add (((Nat.mod_modEq r m).symm.pow j.val).mul_left t.val)
    exact hn ⟨_,hD,Nat.dvd_of_mod_eq_zero (Eq.trans (show _ % m = _ % m from hmod) hh)⟩
  · rintro h ⟨d,hd,hdiv⟩
    rw [hf,mul_pow] at hd
    obtain ⟨t,v,htd,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hpure : PureFactors (W^2) m := fun q pr hq => h q pr (pr.dvd_of_dvd_pow hq)
    have hv1 := (pure_factors_iff_all_divisors (Nat.pow_pos hw) (by omega)).mp hpure v hv
    have hvm : v ≡ 1 [MOD m] := by change v%m=1%m; rwa [Nat.mod_eq_of_lt (by omega : 1<m)]
    have hh : p*x+t*v ≡ b+t [MOD m] := by simpa using ha.add (hvm.mul_left t)
    have htpos := Nat.le_of_dvd (Nat.pow_pos hb (n:=2)) htd
    exact ht.1 ⟨t,by omega⟩ htd (Nat.mod_eq_zero_of_dvd ((hh.dvd_iff (dvd_refl m)).mp hdiv))

theorem pure_factors_mul {a b m : ℕ} :
    PureFactors (a*b) m ↔ PureFactors a m ∧ PureFactors b m := by
  constructor
  · intro H
    exact ⟨fun q pr d => H q pr (dvd_mul_of_dvd_left d b),
      fun q pr d => H q pr (dvd_mul_of_dvd_right d a)⟩
  · rintro ⟨u,v⟩ q pr hd
    exact (pr.dvd_mul.mp hd).elim (u q pr) (v q pr)

/-- Exact profiles at the first three denominators for every positive k,
including composite n=1260k+1. -/
theorem three_composite_profiles {k : ℕ} (hk : 0<k) :
    let n := 1260*k+1
    ((¬∃ y z, Represents n (252*k+1) y z) ↔ PureFactors n 4 ∧ PureFactors (252*k+1) 4) ∧
    ((¬∃ y z, Represents n (252*k+2) y z) ↔ PureFactors n 9 ∧ PureFactors (126*k+1) 9) ∧
    ((¬∃ y z, Represents n (252*k+3) y z) ↔ PureFactors n 14 ∧ PureFactors (84*k+1) 14) := by
  let n := 1260*k+1
  change ((¬∃ y z, Represents n _ y z) ↔ _) ∧ ((¬∃ y z, Represents n _ y z) ↔ _) ∧
    ((¬∃ y z, Represents n _ y z) ↔ _)
  obtain ⟨a,b,c⟩ := small_window_tables
  have mod4 : n ≡ 1 [MOD 4] := by change (1260*k+1)%4=1; omega
  have mod9 : n ≡ 1 [MOD 9] := by change (1260*k+1)%9=1; omega
  have mod14 : n ≡ 1 [MOD 14] := by change (1260*k+1)%14=1; omega
  refine ⟨?_,?_,?_⟩
  · rw [←pure_factors_mul]
    apply whole_window_iff (p:=n) (x:=252*k+1) (W:=n*(252*k+1)) a (by decide) (by dsimp [n]; omega) (by omega) (by decide)
      (Nat.mul_pos (show 0<n by dsimp [n]; omega) (by omega)) (by dsimp [n]; omega) (by ring) _ (by decide)
    exact mod4.mul (show 252*k+1 ≡ 1 [MOD 4] by change (252*k+1)%4=1; omega)
  · rw [←pure_factors_mul]
    apply whole_window_iff (p:=n) (x:=252*k+2) (W:=n*(126*k+1)) b (by decide) (by dsimp [n]; omega) (by omega) (by decide)
      (Nat.mul_pos (show 0<n by dsimp [n]; omega) (by omega)) (by dsimp [n]; omega) (by ring) _ (by decide)
    exact mod9.mul (show 252*k+2 ≡ 2 [MOD 9] by change (252*k+2)%9=2; omega)
  · rw [←pure_factors_mul]
    apply whole_window_iff (p:=n) (x:=252*k+3) (W:=n*(84*k+1)) c (by decide) (by dsimp [n]; omega) (by omega) (by decide)
      (Nat.mul_pos (show 0<n by dsimp [n]; omega) (by omega)) (by dsimp [n]; omega) (by ring) _ (by decide)
    exact mod14.mul (show 252*k+3 ≡ 3 [MOD 14] by change (252*k+3)%14=3; omega)

/-- Simultaneous failure of the first two denominators forces every prime
factor of n itself to be 1 modulo 36, and exactly those extra restrictions
are needed on top of the paired cofactor profile. -/
theorem composite_pair_iff {k : ℕ} (hk : 0<k) :
    ((¬∃ y z, Represents (1260*k+1) (252*k+1) y z) ∧
      (¬∃ y z, Represents (1260*k+1) (252*k+2) y z)) ↔
    PureFactors (1260*k+1) 36 ∧ PairedProfile k := by
  obtain ⟨h1,h2,_⟩ := three_composite_profiles hk
  rw [h1,h2]
  change _ ↔ _ ∧ PureFactors _ 4 ∧ PureFactors _ 9
  constructor
  · rintro ⟨⟨n4,x⟩,n9,w⟩
    exact ⟨fun q pr hd => by have := n4 q pr hd; have := n9 q pr hd; omega,x,w⟩
  · rintro ⟨h,x,w⟩
    exact ⟨⟨fun q pr hd => by have := h q pr hd; omega,x⟩,
      fun q pr hd => by have := h q pr hd; omega,w⟩

theorem composite_three_iff {k : ℕ} (hk : 0<k) : FirstThreeFail k ↔
    PureFactors (1260*k+1) 252 ∧ PairedProfile k ∧ PureFactors (84*k+1) 14 := by
  obtain ⟨h1,h2,h3⟩ := three_composite_profiles hk
  change ((¬∃ y z, Represents (1260*k+1) (252*k+1) y z) ∧
    (¬∃ y z, Represents (1260*k+1) (252*k+2) y z) ∧
    (¬∃ y z, Represents (1260*k+1) (252*k+3) y z)) ↔ _
  rw [←and_assoc,composite_pair_iff hk,h3]
  constructor
  · rintro ⟨⟨h,pair⟩,hh,w⟩
    exact ⟨fun q pr hd => by have := h q pr hd; have := hh q pr hd; omega,pair,w⟩
  · rintro ⟨h,pair,w⟩
    exact ⟨⟨fun q pr hd => by have := h q pr hd; omega,pair⟩,
      fun q pr hd => by have := h q pr hd; omega,w⟩

#print axioms small_window_tables
#print axioms whole_window_iff
#print axioms three_composite_profiles
#print axioms composite_pair_iff
#print axioms composite_three_iff

end Erdos242Egyptian
