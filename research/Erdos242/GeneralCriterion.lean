module
public import SecondCriterion
public section

namespace Erdos242Egyptian

private theorem conjugate_divisor {m A d e : ℕ} (cop : m.Coprime A)
    (hf : d*e=A^2) (hd : m ∣ A+d) : m ∣ A+e := by
  have hdiv : d ∣ A^2 := ⟨e,hf.symm⟩
  have copd : m.Coprime d := (cop.pow_right 2).coprime_dvd_right hdiv
  have hmul : d*(A+e) = A*(A+d) := by nlinarith only [hf]
  apply copd.dvd_of_dvd_mul_left
  rw [hmul]
  exact dvd_mul_of_dvd_right hd A

/-- A single divisor condition, with no ordering restriction on the chosen
divisor, completely decides a candidate first denominator when the residual
numerator is coprime to px and lies strictly between two and p. -/
theorem coprime_factor_iff {p x m : ℕ} (hm : 3 ≤ m) (hp : m < p) (hx : 0 < x)
    (h5 : 5*x=p+m) (cop : m.Coprime (p*x)) :
    (∃ y z, Represents p x y z) ↔ ∃ d : ℕ, d ∣ (p*x)^2 ∧ m ∣ p*x+d := by
  constructor
  · rintro ⟨y,z,rep⟩
    obtain ⟨d,_,hf,hd⟩ := factor_of_represents (by omega) (by omega) h5 rep
    exact ⟨d,hf,hd⟩
  · rintro ⟨d,⟨e,he⟩,hd⟩
    let A := p*x
    change A^2=d*e at he
    change m ∣ A+d at hd
    have hconj := conjugate_divisor cop he.symm hd
    have hpos : 0 < A := Nat.mul_pos (by omega) hx
    rcases lt_trichotomy d A with hlt|heq|hgt
    · exact factor_pair (d:=d) (e:=e) (by omega) hp hx h5 hlt he.symm hd hconj
    · rw [heq, ← two_mul] at hd
      have htwo := cop.dvd_of_dvd_mul_right hd
      have := Nat.le_of_dvd (by decide : 0<2) htwo
      omega
    · have hsmall : e < A := by
        by_contra! h
        have ha := Nat.mul_lt_mul_of_pos_right hgt hpos
        have hb := Nat.mul_le_mul_left d h
        nlinarith only [he,ha,hb]
      exact factor_pair (d:=e) (e:=d) (by omega) hp hx h5 hsmall
        (by rw [Nat.mul_comm]; exact he.symm) hconj hd

/-- A fixed base h cannot handle p=1 modulo all the parameters using
only the divisors of h². Any modular family based on x=hw must exploit
prime factors of p or w beyond this constant part. -/
theorem fixed_divisors_obstruction {h : ℕ} (hh : 0 < h) :
    ∀ d : ℕ, d ∣ h^2 → ¬ (5*h-1) ∣ h+d := by
  let m := 5*h-1
  have hm : m+1=5*h := by dsimp [m]; omega
  have cop : m.Coprime h := by
    let g := Nat.gcd m h
    have gm : g ∣ m := Nat.gcd_dvd_left _ _
    have gh : g ∣ h := Nat.gcd_dvd_right _ _
    have g5 : g ∣ 5*h := dvd_mul_of_dvd_right gh 5
    have g1 := Nat.dvd_sub g5 gm
    have eq : 5*h-m=1 := by omega
    rw [eq] at g1
    exact Nat.eq_one_of_dvd_one g1
  rintro d ⟨e,he⟩ hd
  have he' := conjugate_divisor cop he.symm hd
  have hdmin : m ≤ h+d := Nat.le_of_dvd (by omega) hd
  have hemin : m ≤ h+e := Nat.le_of_dvd (by omega) he'
  have ha := Nat.mul_lt_mul_of_pos_right (show h<d by omega) hh
  have hb := Nat.mul_le_mul_left d (show h≤e by omega)
  nlinarith only [he,ha,hb]

#print axioms coprime_factor_iff
#print axioms fixed_divisors_obstruction

end Erdos242Egyptian
