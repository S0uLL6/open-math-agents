module

public import FourScaleReduction

@[expose] public section

open Function

namespace Erdos414.OrbitWidth

/-- Two individually escapable classes have an escapable union if no
edge goes from the first class to the second. -/
theorem exit_ordered_union (P Q : ℕ → Prop)
    (exitP : ∀ n, P n → ∃ k, ¬P (step^[k] n))
    (exitQ : ∀ n, Q n → ∃ k, ¬Q (step^[k] n))
    (ordered : ∀ n, P n → ¬Q (step n)) (a : ℕ) :
    ∃ k, ¬(P (step^[k] a) ∨ Q (step^[k] a)) := by
  by_contra! stay
  have neverP (j : ℕ) : ¬P (step^[j] a) := by
    intro into
    have after (k : ℕ) : P (step^[k] (step^[j] a)) := by
      induction k with
      | zero => exact into
      | succ k ih =>
          rw [iterate_succ_apply']
          have h := stay (k+1+j)
          rw [iterate_add_apply, iterate_succ_apply'] at h
          exact h.resolve_right (ordered _ ih)
    obtain ⟨k,h⟩ := exitP _ into
    exact h (after k)
  obtain ⟨k,h⟩ := exitQ a ((stay 0).resolve_left (neverP 0))
  exact h ((stay k).resolve_left (neverP k))

/-- Successively omitting two classes is valid when each class is escapable
and there are no transitions from the first class to the second. -/
theorem four_basin_iff_ordered_complement (P Q : ℕ → Prop)
    (fourP : ∀ n, P n → step n%4=0)
    (fourQ : ∀ n, Q n → step n%4=0)
    (exitP : ∀ n, P n → ∃ k, ¬P (step^[k] n))
    (exitQ : ∀ n, Q n → ∃ k, ¬Q (step^[k] n))
    (ordered : ∀ n, P n → ¬Q (step n)) :
    FourBasin ↔ ∀ a : ℕ, 0<a → a%4=0 → ¬P a → ¬Q a → Meets a 1 := by
  classical
  constructor
  · exact fun all a pos four _ _ => all a pos four
  intro outside a pos four
  have leaves := exit_ordered_union P Q exitP exitQ ordered a
  let k := Nat.find leaves
  have last : ¬(P (step^[k] a) ∨ Q (step^[k] a)) := Nat.find_spec leaves
  have atFour : step^[k] a%4=0 := by
    by_cases eq : k=0
    · simpa [eq] using four
    · have prev : P (step^[k-1] a) ∨ Q (step^[k-1] a) := by
        by_contra h
        have bound : k≤k-1 := Nat.find_min' leaves h
        omega
      have h := prev.elim (fourP _) (fourQ _)
      simpa only [←iterate_succ_apply' step (k-1) a, show (k-1).succ=k by omega] using h
  have bound := iterate_lower pos k
  exact (invariant_iterate basin_invariant pos k).mp
    (outside _ (by omega) atFour (fun h => last (.inl h)) (fun h => last (.inr h)))

/-- Exact scale 4500, with the factor needed for the odd companion. -/
def FourThousandFiveHundredClass (n : ℕ) : Prop :=
  ∃ u : ℕ, n = 4500*u ∧ (4500:ℕ).Coprime u

private theorem same_scale {n : ℕ} (member : FourThousandFiveHundredClass n) :
    4500∣n ∧ (4500:ℕ).Coprime (n/4500) ∧ (625:ℕ).Coprime (n/4500) ∧ (n/4500)%2=1 := by
  obtain ⟨u,rfl,c⟩ := member
  have c2 := c.coprime_dvd_left (by decide : 2∣4500)
  have c5 := c.coprime_dvd_left (by decide : 5∣4500)
  have c625 : (625:ℕ).Coprime u := c5.pow_left 4
  rw [Nat.mul_div_cancel_left _ (by decide : 0<4500)]
  exact ⟨dvd_mul_right ..,c,c625,Nat.odd_iff.mp (Nat.coprime_two_left.mp c2)⟩

theorem prime_power_divisor_count {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p^k).divisors.card=k+1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

private theorem scale_divisor_counts :
    (4500:ℕ).divisors.card=36 ∧ (625:ℕ).divisors.card=5 := by
  have a : (4:ℕ).Coprime (9*125) := by decide
  have b : (9:ℕ).Coprime 125 := by decide
  constructor
  · change (4*(9*125):ℕ).divisors.card=36
    rw [a.card_divisors_mul,b.card_divisors_mul]
    change ((2^2:ℕ).divisors.card)*(((3^2:ℕ).divisors.card)*((5^3:ℕ).divisors.card))=36
    rw [prime_power_divisor_count (by decide : Nat.Prime 2),
      prime_power_divisor_count (by decide : Nat.Prime 3),
      prime_power_divisor_count (by decide : Nat.Prime 5)]
  · exact prime_power_divisor_count (by decide : Nat.Prime 5) 4

theorem large_scale_step_divisible_by_four {n : ℕ} (member : FourThousandFiveHundredClass n) :
    step n%4=0 := by
  obtain ⟨u,rfl,c⟩ := member
  simp only [step,c.card_divisors_mul,scale_divisor_counts.1]
  omega

theorem large_scale_exit_before_flip {u K : ℕ} (flip : step^[K] (625*u)%2=0) :
    ∃ k : ℕ, k≤K ∧ ¬FourThousandFiveHundredClass (step^[k] (4500*u)) := by
  by_contra! inside
  have regular (k : ℕ) (hk : k≤K) := same_scale (inside k hk)
  have ratio : 4500*(625:ℕ).divisors.card=625*(4500:ℕ).divisors.card := by
    rw [scale_divisor_counts.1,scale_divisor_counts.2]
  have sync := matched_scale_prefix (A:=4500) (B:=625) (u:=u) (K:=K) (by decide) ratio
    (fun k hk => ⟨(regular k hk).1,(regular k hk).2.1,(regular k hk).2.2.1⟩) K le_rfl
  have odd := (regular K le_rfl).2.2.2
  omega

private theorem ordered_scale_separation (n : ℕ) (h : TwentyFourClass n) :
    ¬FourThousandFiveHundredClass (step n) := by
  intro bad
  obtain ⟨u,rfl,odd,no⟩ := (twenty_four_class_iff n).mp h
  have c2 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
  have c3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr no
  have c : (24:ℕ).Coprime u := (c2.pow_left 3).mul_left c3
  obtain ⟨v,eq,cv⟩ := bad
  have oddv := Nat.odd_iff.mp (Nat.coprime_two_left.mp (cv.coprime_dvd_left (by decide : 2∣4500)))
  simp only [step,c.card_divisors_mul,show (24:ℕ).divisors.card=8 by decide] at eq
  omega

private theorem twenty_four_exit (escape : OddEscape) (n : ℕ) (h : TwentyFourClass n) :
    ∃ k, ¬TwentyFourClass (step^[k] n) := by
  obtain ⟨u,rfl,od,_⟩ := (twenty_four_class_iff n).mp h
  obtain ⟨K,flip⟩ := escape (9*u) (by omega) (by omega)
  obtain ⟨k,_,hit⟩ := odd_companion_certifies_four_exit flip
  exact ⟨k,hit⟩

private theorem forty_five_hundred_exit (escape : OddEscape) (n : ℕ) (h : FourThousandFiveHundredClass n) :
    ∃ k, ¬FourThousandFiveHundredClass (step^[k] n) := by
  obtain ⟨u,rfl,c⟩ := h
  have odd := Nat.odd_iff.mp (Nat.coprime_two_left.mp (c.coprime_dvd_left (by decide : 2∣4500)))
  obtain ⟨K,flip⟩ := escape (625*u) (by omega) (by omega)
  obtain ⟨k,_,hit⟩ := large_scale_exit_before_flip flip
  exact ⟨k,hit⟩

theorem earlier_scale_exit (escape : OddEscape) (n : ℕ) :
    ∃ k, ¬(TwentyFourClass (step^[k] n) ∨ FourThousandFiveHundredClass (step^[k] n)) :=
  exit_ordered_union TwentyFourClass FourThousandFiveHundredClass
    (twenty_four_exit escape) (forty_five_hundred_exit escape) ordered_scale_separation n

theorem ordered_scale_exclusions (escape : OddEscape) :
    FourBasin ↔ ∀ a : ℕ, 0<a → a%4=0 → ¬TwentyFourClass a →
      ¬FourThousandFiveHundredClass a → Meets a 1 := by
  apply four_basin_iff_ordered_complement TwentyFourClass FourThousandFiveHundredClass
    (fun _ => twenty_four_step_divisible_by_four) (fun _ => large_scale_step_divisible_by_four)
    (twenty_four_exit escape) (forty_five_hundred_exit escape) ordered_scale_separation

theorem registered_iff_ordered_scale_complement :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 → ¬TwentyFourClass a →
        ¬FourThousandFiveHundredClass a → Meets a 1) := by
  rw [registered_iff_four_and_odd_escape]
  constructor
  · rintro ⟨basin,escape⟩
    exact ⟨odd_escape_iff_square_cuts.mp escape,(ordered_scale_exclusions escape).mp basin⟩
  · rintro ⟨cuts,outside⟩
    have escape := odd_escape_iff_square_cuts.mpr cuts
    exact ⟨(ordered_scale_exclusions escape).mpr outside,escape⟩

#print axioms exit_ordered_union
#print axioms earlier_scale_exit
#print axioms four_basin_iff_ordered_complement
#print axioms large_scale_step_divisible_by_four
#print axioms large_scale_exit_before_flip
#print axioms ordered_scale_exclusions
#print axioms registered_iff_ordered_scale_complement

end Erdos414.OrbitWidth
