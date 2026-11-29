import SeedBudget.DyadicCofactor

namespace Erdos1052SeedBudget

private theorem height_residues (b : ℕ) :
    ((b+1)%2=0 ∧ (2^(b+1)%30=4 ∨ 2^(b+1)%30=16)) ∨
    ((b+1)%2=1 ∧ (2^(b+1)%30=2 ∨ 2^(b+1)%30=8)) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ _ (b+1),Nat.mul_mod]
    rcases ih with ⟨even,h|h⟩ | ⟨odd,h|h⟩
    · right; exact ⟨by omega,by rw [h]; decide⟩
    · right; exact ⟨by omega,by rw [h]; decide⟩
    · left; exact ⟨by omega,by rw [h]; decide⟩
    · left; exact ⟨by omega,by rw [h]; decide⟩

/-- In the higher even branches the first paid layer restricts the residue
of every prime greater than five whose square divides the odd cofactor. -/
theorem mixed_square_residues {n e v p : ℕ} (hn : RegisteredNumber n) (high : 3≤e)
    (ov : Odd v) (form : padicValNat 2 n=2^e*v) (pp : p.Prime) (large : 5<p)
    (square : p^2 ∣ v) :
    (e%2=0 ∧ (p%30=7 ∨ p%30=13)) ∨ (e%2=1 ∧ (p%30=11 ∨ p%30=29)) := by
  let x : Fin 30 := ⟨2^e%30,Nat.mod_lt _ (by decide)⟩
  let y : Fin 30 := ⟨p%30,Nat.mod_lt _ (by decide)⟩
  let bad (z : ℕ) := z%3=2 ∨ z%5=4 ∨ z%10=6
  have op := pp.odd_of_ne_two (by omega)
  have n3 : ¬3∣p := fun d => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
  have n5 : ¬5∣p := fun d => (by omega : 5≠p) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp d)
  have transport (m : ℕ) (hm : m∣30) : (x.val*y.val)%m=(2^e*p)%m :=
    ((Nat.mod_modEq (2^e) 30).of_dvd hm).mul ((Nat.mod_modEq p 30).of_dvd hm)
  have good : ¬bad (x.val*y.val) := by
    intro h
    dsimp only [bad] at h
    rw [transport 3 (by decide),transport 5 (by decide),transport 10 (by decide)] at h
    exact obstruction_at_layer hn high ov form pp op (i:=1) (by decide) (by simpa using h) square
  have cop : y.val%2=1 ∧ y.val%3≠0 ∧ y.val%5≠0 := by
    dsimp only [y]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2∣30),Nat.mod_mod_of_dvd _ (by decide : 3∣30),
      Nat.mod_mod_of_dvd _ (by decide : 5∣30)]
    obtain ⟨k,hk⟩ := op
    omega
  have table : ∀ i j : Fin 30, (j.val%2=1 ∧ j.val%3≠0 ∧ j.val%5≠0) → ¬bad (i.val*j.val) →
      ((i.val=4 ∨ i.val=16) → j.val=7 ∨ j.val=13) ∧
      ((i.val=2 ∨ i.val=8) → j.val=11 ∨ j.val=29) := by
    dsimp only [bad]
    decide +kernel
  have h := height_residues (e-1)
  rw [Nat.sub_add_cancel (by omega : 1≤e)] at h
  rcases h with ⟨h,z⟩ | ⟨h,z⟩
  · exact Or.inl ⟨h,(table x y cop good).1 z⟩
  · exact Or.inr ⟨h,(table x y cop good).2 z⟩

end Erdos1052SeedBudget
