module

public import OrderedScaleReduction

@[expose] public section

open Function

namespace Erdos414.OrbitWidth

/-- An odd equal-ratio companion certifies exit from any regular scale
class, including a class defined by further restrictions on the quotient. -/
theorem exit_regular_scale (escape : OddEscape) {C : ℕ → Prop} {A B : ℕ}
    (apos : 0<A) (bpos : 0<B) (bodd : B%2=1)
    (ratio : A*B.divisors.card=B*A.divisors.card)
    (regular : ∀ n, C n → A∣n ∧ A.Coprime (n/A) ∧ B.Coprime (n/A) ∧ (n/A)%2=1)
    (n : ℕ) (member : C n) : ∃ k, ¬C (step^[k] n) := by
  obtain ⟨div,_,_,odd⟩ := regular n member
  let u := n/A
  have id : A*u=n := Nat.mul_div_cancel' div
  have odd' : u%2=1 := odd
  have up : 0<u := Nat.pos_of_ne_zero (by
    intro h
    rw [h] at odd'
    contradiction)
  have vp : 0<B*u := Nat.mul_pos bpos up
  have vo : (B*u)%2=1 := by rw [Nat.mul_mod,bodd,odd']
  obtain ⟨K,flip⟩ := escape (B*u) vp vo
  by_contra! stay
  have facts (k : ℕ) (_ : k≤K) := regular _ (stay k)
  have sync := matched_scale_prefix (A:=A) (B:=B) (u:=u) (K:=K) apos ratio
    (fun k hk => by rw [id]; exact ⟨(facts k hk).1,(facts k hk).2.1,(facts k hk).2.2.1⟩) K le_rfl
  rw [id] at sync
  have od := (facts K le_rfl).2.2.2
  have outcome : (B*(step^[K] n/A))%2=1 := by rw [Nat.mul_mod,bodd,od]
  omega

/-- The divisor restriction ensures every step is a multiple of both
eight and nine, so the class cannot lead to either smaller scale class. -/
def NineThousandClass (n : ℕ) : Prop :=
  ∃ u : ℕ, n=9000*u ∧ (9000:ℕ).Coprime u ∧ 3∣u.divisors.card

private theorem third_scale_counts :
    (9000:ℕ).divisors.card=48 ∧ (1875:ℕ).divisors.card=10 := by
  have a : (8:ℕ).Coprime (9*125) := by decide
  have b : (9:ℕ).Coprime 125 := by decide
  have c : (3:ℕ).Coprime 625 := by decide
  have two : Nat.Prime 2 := by decide
  have three : Nat.Prime 3 := by decide
  have five : Nat.Prime 5 := by decide
  constructor
  · change (8*(9*125):ℕ).divisors.card=48
    rw [a.card_divisors_mul,b.card_divisors_mul]
    change ((2^3:ℕ).divisors.card)*(((3^2:ℕ).divisors.card)*((5^3:ℕ).divisors.card))=48
    rw [prime_power_divisor_count two,prime_power_divisor_count three,prime_power_divisor_count five]
  · change (3*625:ℕ).divisors.card=10
    rw [c.card_divisors_mul]
    have m : (3:ℕ).divisors.card=2 := by simpa only [pow_one] using prime_power_divisor_count three 1
    have f : (625:ℕ).divisors.card=5 := prime_power_divisor_count five 4
    rw [m,f]

theorem nine_thousand_step_dvd {n : ℕ} (member : NineThousandClass n) :
    8∣step n ∧ 9∣step n := by
  obtain ⟨u,rfl,c,⟨v,hv⟩⟩ := member
  simp only [step,c.card_divisors_mul,third_scale_counts.1,hv]
  exact ⟨⟨1125*u+18*v,by omega⟩,⟨1000*u+16*v,by omega⟩⟩

private theorem nine_thousand_exit (escape : OddEscape) (n : ℕ)
    (member : NineThousandClass n) : ∃ k, ¬NineThousandClass (step^[k] n) := by
  apply exit_regular_scale (A:=9000) (B:=1875) escape (by decide) (by decide) (by decide)
  · rw [third_scale_counts.1,third_scale_counts.2]
  · intro x hx
    obtain ⟨u,rfl,c,_⟩ := hx
    have cB := (c.pow_left 2).coprime_dvd_left (by decide : 1875∣(9000:ℕ)^2)
    have odd := Nat.odd_iff.mp (Nat.coprime_two_left.mp (c.coprime_dvd_left (by decide : 2∣9000)))
    rw [Nat.mul_div_cancel_left _ (by decide : 0<9000)]
    exact ⟨dvd_mul_right ..,c,cB,odd⟩
  · exact member

private def EarlierScales (n : ℕ) : Prop := TwentyFourClass n ∨ FourThousandFiveHundredClass n

/-- The first three removable classes, with the highest-priority class first. -/
def ThreeScaleClass (n : ℕ) : Prop :=
  NineThousandClass n ∨ TwentyFourClass n ∨ FourThousandFiveHundredClass n

theorem three_scale_step_four {n : ℕ} (member : ThreeScaleClass n) : step n%4=0 := by
  rcases member with h|h
  · have := (nine_thousand_step_dvd h).1
    omega
  · exact h.elim twenty_four_step_divisible_by_four large_scale_step_divisible_by_four

private theorem third_scale_separation (n : ℕ) (h : NineThousandClass n) :
    ¬EarlierScales (step n) := by
  intro bad
  have ⟨hd8,hd9⟩ := nine_thousand_step_dvd h
  rcases bad with bad|bad
  · rcases bad with one|two <;> omega
  · obtain ⟨u,eq,c⟩ := bad
    have odd := Nat.odd_iff.mp (Nat.coprime_two_left.mp (c.coprime_dvd_left (by decide : 2∣4500)))
    omega

theorem three_scale_exit (escape : OddEscape) (n : ℕ) :
    ∃ k, ¬ThreeScaleClass (step^[k] n) :=
  exit_ordered_union NineThousandClass EarlierScales (nine_thousand_exit escape)
    (fun x _ => earlier_scale_exit escape x) third_scale_separation n

theorem three_scale_exclusions (escape : OddEscape) :
    FourBasin ↔ ∀ a : ℕ, 0<a → a%4=0 → ¬TwentyFourClass a →
      ¬FourThousandFiveHundredClass a → ¬NineThousandClass a → Meets a 1 := by
  have reduction := four_basin_iff_ordered_complement NineThousandClass EarlierScales
    (fun _ h => by have := (nine_thousand_step_dvd h).1; omega)
    (fun _ h => h.elim twenty_four_step_divisible_by_four large_scale_step_divisible_by_four)
    (nine_thousand_exit escape) (fun n _ => earlier_scale_exit escape n) third_scale_separation
  · constructor
    · intro h a pos four x y z
      exact h a pos four
    · intro h
      apply reduction.mpr
      intro a pos four z xy
      exact h a pos four (fun hit => xy (.inl hit)) (fun hit => xy (.inr hit)) z

theorem registered_iff_three_scale_complement :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 → ¬TwentyFourClass a →
        ¬FourThousandFiveHundredClass a → ¬NineThousandClass a → Meets a 1) := by
  rw [registered_iff_four_and_odd_escape]
  constructor
  · rintro ⟨basin,escape⟩
    exact ⟨odd_escape_iff_square_cuts.mp escape,(three_scale_exclusions escape).mp basin⟩
  · rintro ⟨cuts,outside⟩
    have escape := odd_escape_iff_square_cuts.mpr cuts
    exact ⟨(three_scale_exclusions escape).mpr outside,escape⟩

#print axioms exit_regular_scale
#print axioms nine_thousand_step_dvd
#print axioms three_scale_exclusions
#print axioms registered_iff_three_scale_complement

end Erdos414.OrbitWidth
