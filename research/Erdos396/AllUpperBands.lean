module

public import WindowBands
public import PrimaryWindowInput

public section

namespace Erdos396.LocalCarries

open Finset

/-- On a single polynomial family of windows every bounded prime supplies
the requested surplus of carries, while the full primary part of each larger
prime is an arbitrarily high-order smooth divisor. The power-family input is
the published Balog–Wooley construction in OMA.PrimorialScreen. -/
theorem simultaneous_primary_windows (L u B T Q : ℕ) (hQ : 0<Q) :
    ∃ D R : ℕ, 0<D ∧ 0<R ∧ ∀ t : ℕ, 0<t →
      let X := D*t^R
      L+1 ≤ X ∧ Q ∣ X ∧
      ∀ s, 0<s → s≤L → ∀ p : ℕ, p.Prime →
       (p≤B → (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
       (L<p → p ∣ X-s → (p^(X-s).factorization p)^u ≤ X-s) := by
  obtain ⟨A,R,hA,hR,hfam⟩ := OMA.PrimorialScreen.aligned_primary_windows L u
  let E := L+(L+T)+1
  let K := Q*B.factorial^E
  let D := A*K^R
  have hK : 0<K := Nat.mul_pos hQ (pow_pos (Nat.factorial_pos _) _)
  have hD : 0<D := Nat.mul_pos hA (pow_pos hK R)
  refine ⟨D,R,hD,hR,?_⟩
  intro t ht
  let X := D*t^R
  have hx : X=A*(K*t)^R := calc
    X = (A*K^R)*t^R := rfl
    _ = A*(K^R*t^R) := Nat.mul_assoc ..
    _ = A*(K*t)^R := congrArg (A*·) (mul_pow K t R).symm
  obtain ⟨hxL,_,hlarge⟩ := hfam (K*t) (Nat.mul_pos hK ht)
  change L+1≤A*(K*t)^R at hxL
  rw [←hx] at hxL hlarge
  have hKX : K ∣ X := (dvd_pow_self K hR.ne').trans
    ((dvd_mul_left (K^R) A).trans (dvd_mul_right D (t^R)))
  refine ⟨hxL,(dvd_mul_right Q _).trans hKX,?_⟩
  intro s hs hsL p hp
  have hm : 0 < X-s := by omega
  constructor
  · intro hpB
    apply surplus_before_multiple hm hp hs hsL
    rw [Nat.sub_add_cancel (by omega : s≤X)]
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) E).trans
      ((dvd_mul_left (B.factorial^E) Q).trans hKX)
  · intro hpL hpm
    have hlog := hlarge s hs hsL p hp hpL hpm
    rw [←pow_mul, Nat.mul_comm]
    exact Nat.pow_le_of_le_log hm.ne' hlog

/-- Every upper band, including the zero quotient band of primes above the
square root, is clear on every member of the family. The small-prime
conditions hold at the same time and for every position. -/
theorem all_upper_bands_clear (L B T Q : ℕ) (hQ : 0<Q) :
    ∃ D R : ℕ, 0<D ∧ 0<R ∧ ∀ t : ℕ, 0<t →
      let X := D*t^R
      let n := X-1
      L≤n ∧ Q∣X ∧
      (∀ p : ℕ, p.Prime → L<p → n<p^3 → L≤n%p) ∧ UpperBand n L ∧
      (∀ s, 0<s → s≤L → ∀ p : ℕ, p.Prime → p≤B →
        (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) := by
  obtain ⟨D,R,hD,hR,fam⟩ := simultaneous_primary_windows L 3 B T Q hQ
  refine ⟨D,R,hD,hR,?_⟩
  intro t ht
  obtain ⟨hXL,hQX,hprops⟩ := fam t ht
  let X := D*t^R
  let n := X-1
  change L+1≤X at hXL
  have hn : L≤n := by dsimp [n]; omega
  have clear (p : ℕ) (hp : p.Prime) (hLp : L<p) (hbig : n<p^3) : L≤n%p := by
    by_contra! hr
    let s := n%p+1
    have hs : 0<s := Nat.succ_pos _
    have hsL : s≤L := by dsimp [s]; omega
    have hsite : X-s=p*(n/p) := by
      have hde := Nat.mod_add_div n p
      dsimp [s,n] at *; omega
    have hd : p∣X-s := hsite ▸ dvd_mul_right p _
    have he := (hp.dvd_iff_one_le_factorization (by omega : X-s≠0)).mp hd
    have hp1 : p≤p^(X-s).factorization p := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he
    have hv := (hprops s hs hsL p hp).2 hLp hd
    change (p^(X-s).factorization p)^3 ≤ X-s at hv
    have hsq := (Nat.pow_le_pow_left hp1 3).trans hv
    dsimp [n] at hbig
    omega
  exact ⟨hn,hQX,clear,fun p hp hLp hbig hh => False.elim
    ((Nat.not_le_of_lt hh) (clear p hp (by omega) (by omega))),fun s hs hsL p hp =>
      (hprops s hs hsL p hp).1⟩

/-- On the constructed family, only the interval above the small-prime cutoff
and below the power cutoff needs carry estimates. -/
theorem window_of_interior {X L B u : ℕ} (hXL : L+1≤X) (hLB : L≤B)
    (hlocal : ∀ s, 0<s → s≤L → ∀ p : ℕ, p.Prime → p≤B →
      (X-s).factorization p ≤ (X-s).centralBinom.factorization p)
    (hgeom : ∀ s, 0<s → s≤L → ∀ p : ℕ, p.Prime → L<p → p∣X-s →
      (p^(X-s).factorization p)^u ≤ X-s)
    (hinter : ∀ s, 0<s → s≤L → ∀ p : ℕ, p.Prime → B<p → p∣X-s →
      (p^(X-s).factorization p)^u ≤ X-s →
      (X-s).factorization p ≤ (X-s).centralBinom.factorization p) :
    ∀ j<L, X-L-1+j+1 ∣ (X-L-1+j+1).centralBinom := by
  intro j hj
  let s := L-j
  have hs : 0<s := by dsimp [s]; omega
  have hsL : s≤L := Nat.sub_le _ _
  rw [show X-L-1+j+1 = X-s by dsimp [s]; omega]
  apply (Nat.factorization_le_iff_dvd (by omega : X-s≠0) (Nat.centralBinom_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpB : p≤B
    · exact hlocal s hs hsL p hp hpB
    · by_cases hd : p∣X-s
      · exact hinter s hs hsL p hp (by omega) hd (hgeom s hs hsL p hp (by omega) hd)
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Erdos396.LocalCarries
