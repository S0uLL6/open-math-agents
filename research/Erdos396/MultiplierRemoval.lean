module

public import LocalCarries

public section

namespace Erdos396.LocalCarries

/-- The exact registered statement. The multiplier controls both the required
divisibility and the length of the window. -/
@[expose] def WeightedWindows : Prop :=
  ∀ r : ℕ, ∃ a d : ℕ, 0 < d ∧
    ∀ j : ℕ, j < r * d → a + j + 1 ∣ d * (a + j + 1).centralBinom

/-- Taking the multiplier to be one gives windows of ordinary divisibility. -/
@[expose] def OrdinaryWindows : Prop :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ j < L, a + j + 1 ∣ (a + j + 1).centralBinom

/-- At each point before a common multiple of `d` and the small prime powers,
the multiplier can be removed. -/
theorem remove_at_aligned_point {n s L d : ℕ} (hn : 0 < n) (hs : 0 < s) (hsL : s ≤ L)
    (hd : 0 < d) (halign : d ∣ n + s)
    (hloc : ∀ p : ℕ, p.Prime → p ≤ L →
      n.factorization p ≤ n.centralBinom.factorization p)
    (hw : n ∣ d * n.centralBinom) : n ∣ n.centralBinom := by
  apply (Nat.factorization_le_iff_dvd hn.ne' (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · by_cases hpn : p ∣ n
      · have hps : p ∣ s := (Nat.dvd_add_iff_right hpn).mpr (hpd.trans halign)
        exact hloc p hp ((Nat.le_of_dvd hs hps).trans hsL)
      · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
    · have hv := (Nat.factorization_le_iff_dvd hn.ne'
        (Nat.mul_ne_zero hd.ne' (Nat.centralBinom_ne_zero n))).mpr hw p
      simpa [Nat.factorization_mul hd.ne' (Nat.centralBinom_ne_zero n),
        Nat.factorization_eq_zero_of_not_dvd hpd] using hv
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The weighted assertion already supplies ordinary windows past any cutoff,
with the right endpoint in any prescribed zero residue class. Every small
prime simultaneously receives an arbitrary surplus in every site's own
central binomial. -/
theorem aligned_ordinary_of_weighted (h : WeightedWindows) (B L T A Q : ℕ) (hQ : 0 < Q) :
    ∃ a ≥ A, Q ∣ a + L + 1 ∧
      ∀ j < L, (a + j + 1 ∣ (a + j + 1).centralBinom) ∧
        ∀ p : ℕ, p.Prime → p ≤ B →
        (a + j + 1).factorization p + T ≤ (a + j + 1).centralBinom.factorization p := by
  let E := L + (L + T) + 1
  let c := Q * (max B L).factorial ^ E
  let r := (A + L + 2) + c
  obtain ⟨z, d, hd, hwin⟩ := h r
  let D := c * d
  let x := z + A + L + 1
  let m := D * (x / D) + D
  let a := m - L - 1
  have hc : 0 < c := Nat.mul_pos hQ (pow_pos (Nat.factorial_pos _) _)
  have hD : 0 < D := Nat.mul_pos hc hd
  have hmod := Nat.mod_add_div x D
  have hr := Nat.mod_lt x hD
  have hmx : x < m ∧ m ≤ x + D := by dsimp [m]; omega
  have hma : a + L + 1 = m := by dsimp [a,x] at *; omega
  have ha : z + A ≤ a := by dsimp [a,x] at *; omega
  have hDm : D ∣ m := dvd_add (dvd_mul_right D _) dvd_rfl
  have hcm : c ∣ m := (dvd_mul_right c d).trans hDm
  have hdm : d ∣ m := (dvd_mul_left d c).trans hDm
  have hlen : A + L + 2 + D ≤ r * d := by
    dsimp [r, D]
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hd) _
  refine ⟨a, by omega, hma ▸ ((dvd_mul_right Q _).trans hcm), ?_⟩
  intro j hj
  let n := a + j + 1
  let s := L - j
  have hn : 0 < n := by dsimp [n]; omega
  have hs : 0 < s := by dsimp [s]; omega
  have hsL : s ≤ L := Nat.sub_le _ _
  have hns : n + s = m := by dsimp [n,s]; omega
  have hsur (p : ℕ) (hp : p.Prime) (hpB : p ≤ max B L) :
      n.factorization p + T ≤ n.centralBinom.factorization p := by
    apply surplus_before_multiple hn hp hs hsL
    rw [hns]
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) E).trans
      ((dvd_mul_left ((max B L).factorial ^ E) Q).trans hcm)
  have hindex : a + j - z < r * d := by dsimp [x] at hmx; omega
  have hw := hwin (a + j - z) hindex
  rw [show z + (a + j - z) + 1 = n by dsimp [n]; omega] at hw
  refine ⟨remove_at_aligned_point hn hs hsL hd (hns ▸ hdm) ?_ hw, ?_⟩
  · intro p hp hpL
    exact (Nat.le_add_right _ T).trans (hsur p hp (hpL.trans (Nat.le_max_right _ _)))
  · intro p hp hpB
    exact hsur p hp (hpB.trans (Nat.le_max_left _ _))

/-- In the registered statement the common multiplier can always be fixed to
one, without limiting the lengths that can be obtained. -/
theorem weighted_iff_ordinary : WeightedWindows ↔ OrdinaryWindows := by
  constructor
  · intro h L
    obtain ⟨a, _, _, hall⟩ := aligned_ordinary_of_weighted h 0 L 0 0 1 (by decide)
    exact ⟨a, fun j hj => (hall j hj).1⟩
  · intro h r
    obtain ⟨a, ha⟩ := h r
    exact ⟨a, 1, by decide, by simpa using ha⟩

end Erdos396.LocalCarries
