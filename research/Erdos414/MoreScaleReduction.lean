module

public import ThirdScaleReduction

@[expose] public section

open Function

namespace Erdos414.OrbitWidth

/-- The first extra scale has an odd companion at 2025. -/
def FortyEightSixtyClass (n : ℕ) : Prop :=
  ∃ u : ℕ, n=4860*u ∧ (4860:ℕ).Coprime u ∧ (3∣u.divisors.card ∨ ¬5∣u.divisors.card)

/-- The second extra scale has an odd companion at 6561. -/
def FortyThousandEightHundredTwentyFourClass (n : ℕ) : Prop :=
  ∃ u : ℕ, n=40824*u ∧ (40824:ℕ).Coprime u ∧
    (u.divisors.card%2=1 ∨ ¬3∣u.divisors.card ∨ 27∣u.divisors.card)

private theorem first_scale_counts :
    (4860:ℕ).divisors.card=36 ∧ (2025:ℕ).divisors.card=15 := by
  have two : Nat.Prime 2 := by decide
  have three : Nat.Prime 3 := by decide
  have five : Nat.Prime 5 := by decide
  constructor
  · change (4*(243*5):ℕ).divisors.card=36
    rw [(by decide : (4:ℕ).Coprime (243*5)).card_divisors_mul,
      (by decide : (243:ℕ).Coprime 5).card_divisors_mul]
    change (2^2:ℕ).divisors.card*((3^5:ℕ).divisors.card*(5^1:ℕ).divisors.card)=36
    rw [prime_power_divisor_count two,prime_power_divisor_count three,prime_power_divisor_count five]
  · change (81*25:ℕ).divisors.card=15
    rw [(by decide : (81:ℕ).Coprime 25).card_divisors_mul]
    change (3^4:ℕ).divisors.card*(5^2:ℕ).divisors.card=15
    rw [prime_power_divisor_count three,prime_power_divisor_count five]

private theorem second_scale_counts :
    (40824:ℕ).divisors.card=56 ∧ (6561:ℕ).divisors.card=9 := by
  have two : Nat.Prime 2 := by decide
  have three : Nat.Prime 3 := by decide
  have seven : Nat.Prime 7 := by decide
  constructor
  · change (8*(729*7):ℕ).divisors.card=56
    rw [(by decide : (8:ℕ).Coprime (729*7)).card_divisors_mul,
      (by decide : (729:ℕ).Coprime 7).card_divisors_mul]
    have ht : (8:ℕ).divisors.card=4 := prime_power_divisor_count two 3
    have hthree : (729:ℕ).divisors.card=7 := prime_power_divisor_count three 6
    have hs : (7:ℕ).divisors.card=2 := prime_power_divisor_count seven 1
    rw [ht,hthree,hs]
  · exact prime_power_divisor_count three 8

private theorem odd_quotient {A u : ℕ} (even : 2∣A) (coprime : A.Coprime u) :
    u%2=1 :=
  Nat.odd_iff.mp (Nat.coprime_two_left.mp (coprime.coprime_dvd_left even))

private theorem old_class_moduli {n : ℕ} (member : ThreeScaleClass n) :
    3∣n ∧ ¬27∣n ∧ ¬16∣n ∧ (9∣n → 5∣n) := by
  rcases member with ⟨u,rfl,c,_⟩|h
  · have odd := odd_quotient (by decide : 2∣9000) c
    have noThree := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
      (c.coprime_dvd_left (by decide : 3∣9000))
    omega
  · rcases h with h24|⟨u,rfl,c⟩
    · rcases h24 with h24|h120 <;> omega
    · have odd := odd_quotient (by decide : 2∣4500) c
      have noThree := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
        (c.coprime_dvd_left (by decide : 3∣4500))
      omega

theorem first_scale_step_moduli {n : ℕ} (member : FortyEightSixtyClass n) :
    step n%4=0 ∧ 9∣step n ∧ (27∣step n ∨ ¬5∣step n) := by
  obtain ⟨u,rfl,c,threshold⟩ := member
  simp only [step,c.card_divisors_mul,first_scale_counts.1]
  omega

theorem second_scale_step_moduli {n : ℕ} (member : FortyThousandEightHundredTwentyFourClass n) :
    8∣step n ∧ (16∣step n ∨ ¬3∣step n ∨ 27∣step n) := by
  obtain ⟨u,rfl,c,threshold⟩ := member
  have odd := odd_quotient (by decide : 2∣40824) c
  simp only [step,c.card_divisors_mul,second_scale_counts.1]
  omega

private theorem regular_values {A B n : ℕ} (positive : 0<A) (even : 2∣A)
    (bdiv : B∣A^2) (member : ∃ u : ℕ, n=A*u ∧ A.Coprime u) :
    A∣n ∧ A.Coprime (n/A) ∧ B.Coprime (n/A) ∧ (n/A)%2=1 := by
  obtain ⟨u,rfl,c⟩ := member
  rw [Nat.mul_div_cancel_left _ positive]
  exact ⟨dvd_mul_right ..,c,(c.pow_left 2).coprime_dvd_left bdiv,odd_quotient even c⟩

private theorem first_scale_exit (escape : OddEscape) (n : ℕ)
    (member : FortyEightSixtyClass n) : ∃ k, ¬FortyEightSixtyClass (step^[k] n) := by
  apply exit_regular_scale (A:=4860) (B:=2025) escape (by decide) (by decide) (by decide)
  · rw [first_scale_counts.1,first_scale_counts.2]
  · rintro x ⟨u,e,c,_⟩
    exact regular_values (by decide) (by decide : 2∣4860)
      (by decide : 2025∣(4860:ℕ)^2) ⟨u,e,c⟩
  · exact member

private theorem second_scale_exit (escape : OddEscape) (n : ℕ)
    (member : FortyThousandEightHundredTwentyFourClass n) :
    ∃ k, ¬FortyThousandEightHundredTwentyFourClass (step^[k] n) := by
  apply exit_regular_scale (A:=40824) (B:=6561) escape (by decide) (by decide) (by decide)
  · rw [second_scale_counts.1,second_scale_counts.2]
  · rintro x ⟨u,e,c,_⟩
    exact regular_values (by decide) (by decide : 2∣40824)
      (by decide : 6561∣(40824:ℕ)^2) ⟨u,e,c⟩
  · exact member

private theorem first_scale_separation (n : ℕ) (member : FortyEightSixtyClass n) :
    ¬ThreeScaleClass (step n) := by
  intro h
  have ⟨_,nine,next⟩ := first_scale_step_moduli member
  obtain ⟨_,no27,_,five⟩ := old_class_moduli h
  exact (next.resolve_left no27) (five nine)

private def FourScaleClass (n : ℕ) : Prop := FortyEightSixtyClass n ∨ ThreeScaleClass n

private theorem four_scale_step_four {n : ℕ} (member : FourScaleClass n) : step n%4=0 :=
  member.elim (fun h => (first_scale_step_moduli h).1) three_scale_step_four

private theorem four_scale_exit (escape : OddEscape) (n : ℕ) :
    ∃ k, ¬FourScaleClass (step^[k] n) :=
  exit_ordered_union FortyEightSixtyClass ThreeScaleClass
    (first_scale_exit escape) (fun x _ => three_scale_exit escape x) first_scale_separation n

private theorem second_scale_separation (n : ℕ) (member : FortyThousandEightHundredTwentyFourClass n) :
    ¬FourScaleClass (step n) := by
  intro bad
  have ⟨eight,next⟩ := second_scale_step_moduli member
  rcases bad with ⟨u,e,c,_⟩|h
  · have odd := odd_quotient (by decide : 2∣4860) c
    omega
  · obtain ⟨three,no27,no16,_⟩ := old_class_moduli h
    exact no27 ((next.resolve_left no16).resolve_left (fun h => h three))

theorem five_scale_exclusions (escape : OddEscape) :
    FourBasin ↔ ∀ a : ℕ, 0<a → a%4=0 → ¬ThreeScaleClass a →
      ¬FortyEightSixtyClass a → ¬FortyThousandEightHundredTwentyFourClass a → Meets a 1 := by
  have reduction := four_basin_iff_ordered_complement FortyThousandEightHundredTwentyFourClass FourScaleClass
    (fun _ h => by have := (second_scale_step_moduli h).1; omega)
    (fun _ => four_scale_step_four) (second_scale_exit escape) (fun n _ => four_scale_exit escape n)
    second_scale_separation
  constructor
  · intro h a pos four x y z
    exact h a pos four
  · intro h
    apply reduction.mpr
    intro a pos four z xy
    exact h a pos four (fun ne => xy (.inr ne)) (fun ne => xy (.inl ne)) z

theorem registered_iff_five_scale_complement :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 → ¬ThreeScaleClass a →
        ¬FortyEightSixtyClass a → ¬FortyThousandEightHundredTwentyFourClass a → Meets a 1) := by
  rw [registered_iff_four_and_odd_escape]
  constructor
  · rintro ⟨basin,escape⟩
    exact ⟨odd_escape_iff_square_cuts.mp escape,(five_scale_exclusions escape).mp basin⟩
  · rintro ⟨cuts,outside⟩
    have escape := odd_escape_iff_square_cuts.mpr cuts
    exact ⟨(five_scale_exclusions escape).mpr outside,escape⟩

#print axioms first_scale_step_moduli
#print axioms second_scale_step_moduli
#print axioms five_scale_exclusions
#print axioms registered_iff_five_scale_complement

end Erdos414.OrbitWidth
