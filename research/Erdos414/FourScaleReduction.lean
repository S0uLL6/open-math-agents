module

public import RationalScales

@[expose] public section

open Function

namespace Erdos414.OrbitWidth

/-- Exactly the positive 24u with u coprime to six. -/
def TwentyFourClass (n : ℕ) : Prop := n%144=24 ∨ n%144=120

instance (n : ℕ) : Decidable (TwentyFourClass n) := by unfold TwentyFourClass; infer_instance

theorem twenty_four_class_iff (n : ℕ) :
    TwentyFourClass n ↔ ∃ u : ℕ, n=24*u ∧ u%2=1 ∧ ¬3∣u := by
  unfold TwentyFourClass
  constructor
  · intro res
    have eq := Nat.div_add_mod n 144
    refine ⟨n/24,by rcases res with h|h <;> omega,by rcases res with h|h <;> omega,?_⟩
    rintro ⟨v,ev⟩
    rcases res with h|h <;> omega
  · rintro ⟨u,rfl,odd,no⟩
    have modSix : u%6=1 ∨ u%6=5 := by
      have rem := Nat.mod_lt u (by decide : 0<6)
      have eq := Nat.div_add_mod u 6
      have div3 : u%6≠3 := fun h => no ⟨2*(u/6)+1,by omega⟩
      omega
    have eq := Nat.div_add_mod u 6
    rcases modSix with h|h <;> omega

private theorem twenty_four_factors {n : ℕ} (member : TwentyFourClass n) :
    24∣n ∧ (24:ℕ).Coprime (n/24) ∧ (9:ℕ).Coprime (n/24) ∧ (n/24)%2=1 := by
  obtain ⟨u,rfl,odd,no⟩ := (twenty_four_class_iff n).mp member
  have c2 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
  have c3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr no
  rw [Nat.mul_div_cancel_left _ (by decide : 0<24)]
  exact ⟨dvd_mul_right ..,(c2.pow_left 3).mul_left c3,c3.pow_left 2,odd⟩

theorem twenty_four_step_divisible_by_four {n : ℕ} (member : TwentyFourClass n) : step n%4=0 := by
  obtain ⟨u,rfl,odd,no⟩ := (twenty_four_class_iff n).mp member
  have c2 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
  have c3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr no
  have cop : (24:ℕ).Coprime u := (c2.pow_left 3).mul_left c3
  simp only [step,cop.card_divisors_mul,show (24:ℕ).divisors.card=8 by decide]
  omega

/-- A parity change on the companion trajectory provides a numerical deadline
for leaving the two residue classes on the base trajectory. -/
theorem odd_companion_certifies_four_exit {u K : ℕ} (flip : step^[K] (9*u)%2=0) :
    ∃ k : ℕ, k≤K ∧ ¬TwentyFourClass (step^[k] (24*u)) := by
  by_contra! inside
  have facts (k : ℕ) (hk : k≤K) := twenty_four_factors (inside k hk)
  have eq := matched_scale_prefix (A:=24) (B:=9) (u:=u) (K:=K) (by decide) (by decide)
    (fun k hk => ⟨(facts k hk).1,(facts k hk).2.1,(facts k hk).2.2.1⟩) K le_rfl
  have odd := (facts K le_rfl).2.2.2
  omega

/-- Under universal odd escape, every four-divisible starting value reaches a
four-divisible value outside the omitted classes. The limit can be set to the
first parity-change time on 9u when a=24u. -/
theorem every_four_reaches_complement (escape : OddEscape) {a : ℕ} (pos : 0<a) (four : a%4=0) :
    ∃ k : ℕ, step^[k] a%4=0 ∧ ¬TwentyFourClass (step^[k] a) := by
  by_cases member : TwentyFourClass a
  · obtain ⟨u,eq,odd,_⟩ := (twenty_four_class_iff a).mp member
    obtain ⟨K,flip⟩ := escape (9*u) (by omega) (by omega)
    obtain ⟨i,_,out⟩ := odd_companion_certifies_four_exit flip
    have exits : ∃ k : ℕ, ¬TwentyFourClass (step^[k] a) := ⟨i,eq ▸ out⟩
    let k := Nat.find exits
    have last : ¬TwentyFourClass (step^[k] a) := Nat.find_spec exits
    have kp : 0<k := by
      by_contra! zero
      have kz : k=0 := by omega
      exact last (by simpa [kz] using member)
    have prev : TwentyFourClass (step^[k-1] a) := by
      by_contra bad
      have bound : k≤k-1 := Nat.find_min' exits bad
      omega
    have arrives := twenty_four_step_divisible_by_four prev
    exact ⟨k,by simpa only [←iterate_succ_apply' step (k-1) a,show (k-1).succ=k by omega] using arrives,last⟩
  · exact ⟨0,four,member⟩

theorem four_basin_iff_complement (escape : OddEscape) :
    FourBasin ↔ ∀ a : ℕ, 0<a → a%4=0 → ¬TwentyFourClass a → Meets a 1 := by
  constructor
  · exact fun all a pos four _ => all a pos four
  · intro outside a pos four
    obtain ⟨k,zero,valid⟩ := every_four_reaches_complement escape pos four
    have bound := iterate_lower pos k
    exact (invariant_iterate basin_invariant pos k).mp (outside _ (by omega) zero valid)

theorem registered_iff_cuts_and_four_complement :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 → ¬TwentyFourClass a → Meets a 1) := by
  rw [registered_iff_four_and_odd_escape]
  constructor
  · rintro ⟨basin,escape⟩
    exact ⟨odd_escape_iff_square_cuts.mp escape,(four_basin_iff_complement escape).mp basin⟩
  · rintro ⟨cuts,outside⟩
    have escape := odd_escape_iff_square_cuts.mpr cuts
    exact ⟨(four_basin_iff_complement escape).mpr outside,escape⟩

#print axioms twenty_four_class_iff
#print axioms twenty_four_step_divisible_by_four
#print axioms odd_companion_certifies_four_exit
#print axioms every_four_reaches_complement
#print axioms four_basin_iff_complement
#print axioms registered_iff_cuts_and_four_complement

end Erdos414.OrbitWidth
