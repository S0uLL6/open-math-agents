module

public import SeparatedOrders
public import Mathlib.RingTheory.Coprime.Lemmas

public section

namespace Erdos396.LocalCarries

open Finset

/-- Each tag contributes its own divisor larger than Z to N. -/
private theorem product_from_labels {f : ℕ→ℕ} {Z N : ℕ} (hN : 0<N) (S : Finset ℕ)
    (separate : ∀ s∈S, ∀ d∈S, s≠d → (f s).Coprime (f d))
    (tag : ∀ s∈S, ∃ ell : ℕ, Z<ell ∧ ell∣f s ∧ ell∣N) :
    (Z+1)^S.card≤N := by
  classical
  let g (s : ℕ) := if h : s∈S then (tag s h).choose else 1
  have hg (s) (hs : s∈S) : Z<g s ∧ g s∣f s ∧ g s∣N := by
    simpa only [g,dif_pos hs] using (tag s hs).choose_spec
  have hd : ∏ s∈S, g s ∣ N := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro s hs d hd ne
      exact Nat.coprime_iff_isRelPrime.mp
        (Nat.Coprime.of_dvd (hg s hs).2.1 (hg d hd).2.1 (separate s hs d hd ne))
    · intro s hs
      exact (hg s hs).2.2
  have lower : ∏ _s∈S, (Z+1) ≤ ∏ s∈S, g s :=
    Finset.prod_le_prod' (fun s hs => (hg s hs).1)
  exact (by simpa using lower : (Z+1)^S.card≤∏ s∈S, g s).trans (Nat.le_of_dvd hN hd)

/-- Throughout all members of one progression, a prime p can have a
large primary part at only a bounded number of distinct offsets. The
parameter t is allowed to differ from one offset to the next. -/
theorem order_capacity_windows (L u B T Q Z : ℕ) (hQ : 0<Q) :
    ∃ D R : ℕ, ∃ f : ℕ→ℕ, 0<D ∧ 0<R ∧ R.Coprime Z.factorial ∧
      (∀ s : ℕ, 0<s → s≤L → 0<f s ∧ f s∣R ∧ 2*(u+1)*(f s).totient≤f s) ∧
      (∀ t>0, let X := D*t^R
        L+1≤X ∧ Q∣X ∧
        ∀ s : ℕ, 0<s → s≤L → ∀ p : ℕ, p.Prime →
          (p≤B → (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
          (L<p → p∣X-s → (p^((X-s).factorization p))^u≤X-s)) ∧
      ∀ p : ℕ, p.Prime → L<p → ∀ S : Finset ℕ,
        (∀ s∈S, 0<s ∧ s≤L ∧ ∃ t>0, let X := D*t^R
          p∣X-s ∧ X≤(p^((X-s).factorization p))^(f s)) →
        (Z+1)^S.card≤p-1 := by
  obtain ⟨D,R,f,hD,hR,rough,separated,ratio,properties⟩ :=
    separated_order_windows L u B T Q Z hQ
  refine ⟨D,R,f,hD,hR,rough,ratio,?_,?_⟩
  · intro t ht
    obtain ⟨hx,_,hQX,points⟩ := properties t ht
    refine ⟨hx,hQX,?_⟩
    intro s hs hsL p hp
    obtain ⟨small,carry⟩ := points s hs hsL p hp
    exact ⟨small,fun hl hit => (carry hl hit).1⟩
  · intro p hp hl S visit
    have hp1 := hp.one_lt
    apply product_from_labels (f:=f) (by omega : 0<p-1) S
    · intro s hs d hd ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact separated s d (visit s hs).1 lt (visit d hd).2.1
      · exact (separated d s (visit d hd).1 gt (visit s hs).2.1).symm
    · intro s hs
      obtain ⟨hpos,hupper,t,ht,hit,large⟩ := visit s hs
      obtain ⟨ell,_,hell,hf,offset⟩ :=
        (((properties t ht).2.2.2 s hpos hupper p hp).2 hl hit).2 large
      exact ⟨ell,hell,hf,offset⟩

end Erdos396.LocalCarries
