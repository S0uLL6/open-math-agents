module

public import OddSquareCuts
public import SparseSquares
public import MoreScaleReduction

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- A cut does not need any source whose offset is too large for the chosen power bound. -/
theorem odd_bypass_power_band {k n t : ℕ} (hk : 0<k) (mem : n∈oddBypasses t) :
    (t^2-n+1)^k≤(k^k)^(2^k)*t^2 := by
  have within := mem_Ico.mp (mem_filter.mp mem).1
  have edge := (mem_filter.mp mem).2.2.2
  have jump : t^2-n+1≤n.divisors.card := by
    change t^2<n+n.divisors.card at edge
    omega
  exact (Nat.pow_le_pow_left jump _).trans ((divisor_subpower n k hk).trans
    (Nat.mul_le_mul_left _ within.2.le))

/-- The number of bypasses itself obeys the same arbitrary-power bound. -/
theorem odd_bypass_card_power_bound {k : ℕ} (hk : 0<k) (t : ℕ) :
    (oddBypasses t).card^k≤(k^k)^(2^k)*t^2 := by
  rcases (oddBypasses t).eq_empty_or_nonempty with h|h
  · simp [h,hk.ne']
  let first := (oddBypasses t).min' h
  have source : first∈oddBypasses t := min'_mem _ _
  have subset : oddBypasses t⊆Ico first (t^2) := by
    intro n hn
    exact mem_Ico.mpr ⟨min'_le _ _ hn,(mem_Ico.mp (mem_filter.mp hn).1).2⟩
  have count := card_le_card subset
  rw [Nat.card_Ico] at count
  exact (Nat.pow_le_pow_left (show (oddBypasses t).card≤t^2-first+1 by omega) _).trans
    (odd_bypass_power_band hk source)

/-- With the computable threshold below, the cube bounds every chosen power
of the number of bypasses. In particular the bypass count is subpolynomial. -/
theorem odd_bypass_card_eventually_subpolynomial {k t : ℕ} (hk : 0<k)
    (large : (k^k)^(2^k)≤t) : (oddBypasses t).card^k≤t^3 := by
  exact (odd_bypass_card_power_bound hk t).trans
    (by rw [show t^3=t*t^2 by ring]; exact Nat.mul_le_mul_right _ large)

/-- A prescribed family of odd roots, with polynomially narrower test windows as k grows. -/
def shortCutRoot (k j : ℕ) : ℕ := (2*j+1)^k

def shortCutRadius (k j : ℕ) : ℕ := k^(2^k)*(2*j+1)^2

private theorem short_root_odd (k j : ℕ) : shortCutRoot k j%2=1 := by
  apply Nat.odd_iff.mp
  have base : Odd (2*j+1) := ⟨j, by omega⟩
  exact base.pow

theorem odd_bypass_in_prescribed_band {k j n : ℕ} (hk : 0<k)
    (mem : n∈oddBypasses (shortCutRoot k j)) :
    n∈Ico ((shortCutRoot k j)^2-shortCutRadius k j) ((shortCutRoot k j)^2) := by
  have power := odd_bypass_power_band hk mem
  have scale : (k^k)^(2^k)*(shortCutRoot k j)^2 = (shortCutRadius k j)^k := by
    simp only [shortCutRadius,shortCutRoot,mul_pow,←pow_mul]
    rw [Nat.mul_comm k (2^k),Nat.mul_comm k 2]
  rw [scale] at power
  have width := (Nat.pow_le_pow_iff_left hk.ne').mp power
  have upper := (mem_Ico.mp (mem_filter.mp mem).1).2
  exact mem_Ico.mpr ⟨by omega,upper⟩

/-- Verify odd bypasses only in the short window below the prescribed square. -/
def ShortCutCheck (k j Y : ℕ) : Prop :=
  ∀ n∈Ico ((shortCutRoot k j)^2-shortCutRadius k j) ((shortCutRoot k j)^2),
    n%2=1 → (step n)%2=1 → (shortCutRoot k j)^2<step n → oddSquareBy Y n

instance (k j Y : ℕ) : Decidable (ShortCutCheck k j Y) := by
  unfold ShortCutCheck
  infer_instance

theorem short_cut_check_iff {k j Y : ℕ} (hk : 0<k) :
    ShortCutCheck k j Y ↔ ∀ n∈oddBypasses (shortCutRoot k j), oddSquareBy Y n := by
  constructor
  · intro check n mem
    obtain ⟨_,odd,arrival,over⟩ := mem_filter.mp mem
    exact check n (odd_bypass_in_prescribed_band hk mem) odd arrival over
  · intro all n mem odd arrival over
    exact all n (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,(mem_Ico.mp mem).2⟩,odd,arrival,over⟩)

def PrescribedShortCuts (k : ℕ) : Prop :=
  ∀ B : ℕ, ∃ j Y : ℕ, B≤j ∧ (shortCutRoot k j)^2≤Y ∧ ShortCutCheck k j Y

/-- Passing cuts at arbitrarily large indices in this prescribed family
are equivalent to passing odd-square cuts at unbounded roots. -/
theorem odd_cuts_iff_prescribed_short {k : ℕ} (hk : 0<k) :
    OddCutCertificates ↔ PrescribedShortCuts k := by
  constructor
  · intro cuts B
    obtain ⟨t,Y,large,odd,within,all⟩ := cuts (shortCutRoot k B)
    have sq := Nat.pow_le_pow_left large 2
    refine ⟨B,Y,le_rfl,sq.trans within,(short_cut_check_iff hk).mpr ?_⟩
    intro n hn
    exact odd_square_cut_covers odd within all (mem_filter.mp hn).2.1
      ((mem_Ico.mp (mem_filter.mp hn).1).2.le.trans sq)
  · intro cuts B
    obtain ⟨j,Y,large,within,check⟩ := cuts B
    have root : j≤shortCutRoot k j := by
      unfold shortCutRoot
      exact (show j≤2*j+1 by omega).trans (Nat.le_self_pow hk.ne' _)
    exact ⟨shortCutRoot k j,Y,large.trans root,short_root_odd k j,within,
      (short_cut_check_iff hk).mp check⟩

theorem registered_iff_prescribed_cuts_and_five_scale_complement {k : ℕ} (hk : 0<k) :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      PrescribedShortCuts k ∧ (∀ a : ℕ, 0<a → a%4=0 → ¬ThreeScaleClass a →
        ¬FortyEightSixtyClass a → ¬FortyThousandEightHundredTwentyFourClass a → Meets a 1) :=
  registered_iff_five_scale_complement.trans (and_congr_left fun _ => odd_cuts_iff_prescribed_short hk)

#print axioms odd_bypass_power_band
#print axioms odd_bypass_card_power_bound
#print axioms odd_bypass_card_eventually_subpolynomial
#print axioms odd_bypass_in_prescribed_band
#print axioms short_cut_check_iff
#print axioms odd_cuts_iff_prescribed_short
#print axioms registered_iff_prescribed_cuts_and_five_scale_complement

end Erdos414.OrbitWidth
