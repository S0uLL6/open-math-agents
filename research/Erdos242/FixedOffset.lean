module
public import GeneralCriterion
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public section

namespace Erdos242Egyptian

private theorem flat_multiply {m a b : ℕ} (hm : 1<m)
    (ha : ∀d, d ∣ a → d%m=1) (hb : ∀d, d ∣ b → d%m=1) :
    ∀d, d ∣ a*b → d%m=1 := by
  intro d hd
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [Nat.mul_mod,ha u hu,hb v hv,one_mul,Nat.mod_eq_of_lt hm]

/-- A general obstruction at x=hw. If all divisors of the variable factors
p and w are 1 modulo 5h-1, the constant factors of h² cannot compensate. -/
theorem flat_offset_obstruction {p h w x : ℕ} (hp : 0<p) (hh : 0<h) (hx : x=h*w)
    (eq : 5*x=p+(5*h-1)) (fp : ∀ d, d ∣ p → d%(5*h-1)=1)
    (fw : ∀ d, d ∣ w → d%(5*h-1)=1) : ¬∃ y z, Represents p x y z := by
  let m := 5*h-1
  have hm : 1<m := by dsimp [m]; omega
  have hp1 : p%m=1 := fp p dvd_rfl
  have hw1 : w%m=1 := fw w dvd_rfl
  rintro ⟨y,z,rep⟩
  obtain ⟨d,_,hd,hs⟩ := factor_of_represents hp (show 0<m by omega) eq rep
  rw [show (p*x)^2=h^2*((p*w)*(p*w)) by rw [hx]; ring] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have fpw := flat_multiply hm fp fw
  have hc1 : c%m=1 := flat_multiply hm fpw fpw c hc
  have m1 : Nat.ModEq m p 1 := hp1.trans (Nat.mod_eq_of_lt hm).symm
  have m2 : Nat.ModEq m w 1 := hw1.trans (Nat.mod_eq_of_lt hm).symm
  have m3 : Nat.ModEq m c 1 := hc1.trans (Nat.mod_eq_of_lt hm).symm
  have mul : Nat.ModEq m (p*x) h := by simpa [hx] using m1.mul (m2.mul_left h)
  have add : Nat.ModEq m (p*x+b*c) (h+b) := by simpa using mul.add (m3.mul_left b)
  apply fixed_divisors_obstruction hh b hb
  have raw : (p*x+b*c)%m=(h+b)%m := add
  exact Nat.dvd_of_mod_eq_zero (raw.symm.trans (Nat.mod_eq_zero_of_dvd hs))

/-- In particular, prime p and prime w congruent to one already obstruct
this candidate for every offset h, even when h grows. -/
theorem prime_offset_obstruction {p h w x : ℕ} (pp : p.Prime) (pw : w.Prime)
    (hh : 0<h) (hx : x=h*w) (eq : 5*x=p+(5*h-1))
    (hp1 : p%(5*h-1)=1) (hw1 : w%(5*h-1)=1) : ¬∃ y z, Represents p x y z := by
  have flat {q : ℕ} (pq : q.Prime) (hq : q%(5*h-1)=1) :
      ∀d, d ∣ q → d%(5*h-1)=1 := by
    intro d hd
    rcases (Nat.dvd_prime pq).mp hd with hd|hd
    · rw [hd, Nat.mod_eq_of_lt (by omega)]
    · simpa [hd] using hq
  exact flat_offset_obstruction pp.pos hh hx eq (flat pp hp1) (flat pw hw1)

/-- A simultaneous-primality obstruction for an arbitrarily long finite
window. The theorem is conditional on the displayed, testable primality
assumptions; it does not assert their simultaneous occurrence. -/
theorem fixed_window_obstruction {p H : ℕ} (pp : p.Prime)
    (stride : 420*((5*H).factorial)^2 ∣ p-1)
    (pv : ((p+1)/2).Prime)
    (prime_forms : ∀ h : ℕ, 0<h → h≤H → (1+(p-1)/(5*h)).Prime) :
    p%420=1 ∧ Sieve p ∧
      ∀ h : ℕ, 0<h → h≤H → ¬∃ y z, Represents p ((p-1)/5+h) y z := by
  have ppos := pp.pos
  have d420 : 420 ∣ p-1 := dvd_trans (dvd_mul_right _ _) stride
  have h420 : p%420=1 := by omega
  have hs : Sieve p := by
    apply (registered_half_sieve (Or.inl h420)).mpr
    intro d hd
    rcases (Nat.dvd_prime pv).mp hd with h|h <;> omega
  refine ⟨h420,hs,?_⟩
  intro h hh hH
  let m := 5*h-1
  have hm : 1<m := by dsimp[m]; omega
  have mh : 0<5*h := by omega
  have hdf := Nat.dvd_factorial mh (show 5*h≤5*H by omega)
  have hmf := Nat.dvd_factorial (show 0<m by omega) (show m≤5*H by dsimp[m];omega)
  have hboth : 5*h*m ∣ (5*H).factorial^2 := by rw [pow_two]; exact Nat.mul_dvd_mul hdf hmf
  have hdm : 5*h*m ∣ p-1 := dvd_trans (dvd_mul_of_dvd_right hboth 420) stride
  obtain ⟨b,hb⟩ := hdm
  have he : p-1=5*h*(m*b) := by rw [hb]; ring
  have he5 : p-1 = 5*(h*(m*b)) := by rw [hb]; ring
  have uval : (p-1)/(5*h)=m*b := by rw [he, Nat.mul_div_cancel_left _ mh]
  have hval : (p-1)/5=h*(m*b) := by rw [he5,Nat.mul_div_cancel_left _ (by decide)]
  have hd : m ∣ p-1 := ⟨5*h*b,by rw [hb]; ring⟩
  have hp1 : p%m=1 := by
    obtain ⟨k,hk⟩ := hd
    have eq : p=1+m*k := by omega
    rw [eq,Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hm]
    simp [Nat.mod_eq_of_lt hm]
  have hw1 : (1+(p-1)/(5*h))%m=1 := by
    rw [uval,Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hm]
    simp [Nat.mod_eq_of_lt hm]
  apply prime_offset_obstruction (w:=1+(p-1)/(5*h)) pp (prime_forms h hh hH) hh
  · rw [uval,hval]; ring
  · have hdiff : 5*((p-1)/5)=p-1 := Nat.mul_div_cancel' (dvd_trans (by decide : 5∣420) d420)
    rw [Nat.mul_add,hdiff]
    omega
  · exact hp1
  · exact hw1

#print axioms fixed_window_obstruction
#print axioms flat_offset_obstruction
#print axioms prime_offset_obstruction

end Erdos242Egyptian
