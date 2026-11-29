module

public import PrimePairs

@[expose] public section
open Finset
namespace Erdos470PrimePairs

/-- On the small side of the square hyperbola the quotient is strictly on the large side. -/
theorem upper_quotient {s u : ℕ} (hu : 0 < u) (hus : u < s) : s < s^2/u := by
  apply (Nat.le_div_iff_mul_le hu).mpr
  have hmul := Nat.mul_le_mul_right (s+1) (show u+1 ≤ s by omega)
  nlinarith

/-- A larger shift in the quotient image recovers its smaller shift exactly. -/
theorem reciprocal_floor {s u : ℕ} (hu : 0 < u) (hus : u ≤ s) : s^2/(s^2/u) = u := by
  have huv : u ≤ s^2/u := (Nat.le_div_iff_mul_le hu).mpr (by simpa [pow_two] using Nat.pow_le_pow_left hus 2)
  have lo := Nat.mul_div_le (s^2) u
  have hi := Nat.lt_mul_div_succ (s^2) hu
  apply Nat.div_eq_of_lt_le <;> nlinarith

/-- Exact range of the quotient on 0<u<s. A jump on the upper side identifies
one lower shift, necessarily floor(s²/v). -/
theorem upper_shift_iff_jump {s v : ℕ} (hs : 0 < s) (hv : s < v) :
    (∃ u, 0 < u ∧ u < s ∧ s^2/u = v) ↔ s^2/(v+1) < s^2/v := by
  constructor
  · rintro ⟨u, hu, hus, rfl⟩
    rw [reciprocal_floor hu hus.le]
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    exact Nat.lt_mul_div_succ _ hu
  · intro hj
    have hv0 : 0 < v := by omega
    have hus : s^2/v < s := (Nat.div_lt_iff_lt_mul hv0).mpr (by
      simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hv hs)
    refine ⟨s^2/v, (Nat.zero_le _).trans_lt hj, hus, ?_⟩
    have hi := (Nat.div_lt_iff_lt_mul (show 0 < v+1 by omega)).mp hj
    have hlo := Nat.mul_div_le (s^2) v
    apply Nat.div_eq_of_lt_le <;> nlinarith

/-- Testing larger primes alone is equivalent to the exact pair criterion. The
smaller candidate is uniquely determined and only quotient jumps can work. -/
theorem pairAt_iff_upper_prime {s : ℕ} (hs : Odd s) (hs2 : 2 ≤ s) :
    PairAt s ↔ ∃ v, s < v ∧ (s+v).Prime ∧ (s+s^2/v).Prime ∧ s^2/(v+1) < s^2/v := by
  rw [quotient_iff hs hs2]
  constructor
  · rintro ⟨u, hu, hus, hp, hq⟩
    have hv := upper_quotient hu hus
    exact ⟨s^2/u, hv, hq, (reciprocal_floor hu hus.le).symm ▸ hp,
      (upper_shift_iff_jump (by omega) hv).mp ⟨u,hu,hus,rfl⟩⟩
  · rintro ⟨v, hv, hq, hp, hj⟩
    obtain ⟨u, hu, hus, rfl⟩ := (upper_shift_iff_jump (by omega) hv).mpr hj
    exact ⟨u,hu,hus,reciprocal_floor hu hus.le ▸ hp,hq⟩

private theorem transpose_cutoff {N k : ℕ} (hk : 0 < k) (X : ℕ) :
    X < N/(2*k) ↔ k ≤ N/(2*(X+1)) := by
  change X+1 ≤ N/(2*k) ↔ _
  rw [Nat.le_div_iff_mul_le (by omega),Nat.le_div_iff_mul_le (by omega)]
  rw [show (X+1)*(2*k) = k*(2*(X+1)) by ring]

/-- Count of the arithmetically eligible distinct larger shifts in any upper-side
interval, before testing either candidate for primality. An odd center and a
prime smaller candidate force the smaller shift to be even. -/
theorem even_shift_image_card {s L H : ℕ} (hs : 0 < s) (hL : s ≤ L) :
    (Ioc L H ∩ (((Ico 1 s).filter Even).image (fun u => s^2/u))).card =
      s^2/(2*(L+1)) - s^2/(2*(H+1)) := by
  classical
  let K := Ioc (s^2/(2*(H+1))) (s^2/(2*(L+1)))
  let f (k : ℕ) := s^2/(2*k)
  have small (k : ℕ) (hk : k ∈ K) : 0 < k ∧ 2*k < s := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hk
    have hkp := (Nat.le_div_iff_mul_le (show 0 < 2*(L+1) by omega)).mp h2
    refine ⟨(Nat.zero_le _).trans_lt h1, ?_⟩
    by_contra! ha
    have hm := Nat.mul_le_mul ha (show s+1 ≤ L+1 by omega)
    nlinarith
  have he : K.image f = Ioc L H ∩ (((Ico 1 s).filter Even).image (fun u => s^2/u)) := by
    ext v
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨hk0,hks⟩ := small k hk
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hk
      have hL' := (transpose_cutoff (N:=s^2) hk0 L).mpr hhi
      have hH' := (transpose_cutoff (N:=s^2) hk0 H).not.mpr (by omega)
      exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨hL',by dsimp [f]; omega⟩,
        mem_image.mpr ⟨2*k,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hks⟩,⟨k,by omega⟩⟩,rfl⟩⟩
    · intro h
      obtain ⟨hv,hval⟩ := mem_inter.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hval
      obtain ⟨hu,⟨k,hk⟩⟩ := mem_filter.mp hu
      obtain ⟨hu0,_⟩ := mem_Ico.mp hu
      have huk : u=2*k := by omega
      have hk0 : 0 < k := by omega
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hv
      rw [huk] at hlo hhi ⊢
      have hhar := (transpose_cutoff (N:=s^2) hk0 H).not.mp (by omega)
      exact mem_image.mpr ⟨k,mem_Ioc.mpr ⟨by omega,(transpose_cutoff hk0 L).mp hlo⟩,rfl⟩
  rw [← he,Finset.card_image_of_injOn, Nat.card_Ioc]
  intro k hk l hl heq
  obtain ⟨hk0,hks⟩ := small k hk
  obtain ⟨hl0,hls⟩ := small l hl
  have heq' := congrArg (fun v => s^2/v) heq
  change s^2/(s^2/(2*k)) = s^2/(s^2/(2*l)) at heq'
  rw [reciprocal_floor (by omega) hks.le,reciprocal_floor (by omega) hls.le] at heq'
  omega

end Erdos470PrimePairs
