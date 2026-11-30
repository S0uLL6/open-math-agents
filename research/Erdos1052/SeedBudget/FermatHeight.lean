import SeedBudget.SquareWindow
import SeedBudget.FermatHeight7
import SeedBudget.FermatHeight8
import SeedBudget.FermatHeight9
import SeedBudget.FermatHeight10
import SeedBudget.FermatHeight11
import SeedBudget.FermatHeight12
import SeedBudget.FermatHeight13
import SeedBudget.FermatHeight14
import SeedBudget.FermatHeight15
import SeedBudget.FermatHeight16
import SeedBudget.FermatHeight17
import SeedBudget.FermatHeight18
import SeedBudget.FermatHeight19
import SeedBudget.FermatHeight21
import SeedBudget.FermatHeight22
import SeedBudget.FermatHeight23
import SeedBudget.FermatHeight25
import SeedBudget.FermatHeight26
import SeedBudget.FermatHeight27
import SeedBudget.FermatHeight28
import SeedBudget.FermatHeight29
import SeedBudget.FermatHeight30
import SeedBudget.FermatHeight31
import SeedBudget.FermatHeight32
import SeedBudget.FermatHeight36
import SeedBudget.FermatHeight37
import SeedBudget.FermatHeight38
import SeedBudget.FermatHeight39
import SeedBudget.FermatHeight40
import SeedBudget.FermatHeight42
import SeedBudget.FermatHeight43
import SeedBudget.FermatHeight48
import SeedBudget.FermatHeight52
import SeedBudget.FermatHeight55
import SeedBudget.FermatHeight58
import SeedBudget.FermatHeight61
import SeedBudget.FermatHeight62
import SeedBudget.FermatHeight63
import SeedBudget.FermatHeight64
import SeedBudget.FermatHeight65
import SeedBudget.FermatHeight66

namespace Erdos1052SeedBudget
open Finset
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem old_height_exclusions {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({1,3,4,5,6}:Finset ℕ) := by
  have rem : padicValNat 2 n % (2*2^e) = 2^e := by
    obtain ⟨b,hb⟩ := ov
    have h : 0 < 2^e := by positivity
    rw [form,hb,show 2^e*(2*b+1) = 2^e+b*(2*2^e) by ring,Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  intro mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact hn.2.2.2.2.1 (2^1) (by decide) rem
  · exact hn.2.2.2.2.1 (2^3) (by decide) rem
  · exact hn.2.2.2.2.1 (2^4) (by decide) rem
  · exact hn.2.2.2.1 (2^5) (by decide) rem
  · exact hn.2.2.2.1 (2^6) (by decide) rem

/-- For every odd multiplier, a prime divisor of the corresponding Fermat number
forces a forbidden prime through successor edges at each of these heights. -/
theorem fermat_height_exclusions {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32,36,37,38,39,40,42,43,48,52,55,58,61,62,63,64,65,66} : Finset ℕ) := by
  intro mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FermatHeight7.excluded_heights hn ov form (by decide)
  · exact FermatHeight8.excluded_heights hn ov form (by decide)
  · exact FermatHeight9.excluded_heights hn ov form (by decide)
  · exact FermatHeight10.excluded_heights hn ov form (by decide)
  · exact FermatHeight11.excluded_heights hn ov form (by decide)
  · exact FermatHeight12.excluded_heights hn ov form (by decide)
  · exact FermatHeight13.excluded_heights hn ov form (by decide)
  · exact FermatHeight14.excluded_heights hn ov form (by decide)
  · exact FermatHeight15.excluded_heights hn ov form (by decide)
  · exact FermatHeight16.excluded_heights hn ov form (by decide)
  · exact FermatHeight17.excluded_heights hn ov form (by decide)
  · exact FermatHeight18.excluded_heights hn ov form (by decide)
  · exact FermatHeight19.excluded_heights hn ov form (by decide)
  · exact FermatHeight21.excluded_heights hn ov form (by decide)
  · exact FermatHeight22.excluded_heights hn ov form (by decide)
  · exact FermatHeight23.excluded_heights hn ov form (by decide)
  · exact FermatHeight25.excluded_heights hn ov form (by decide)
  · exact FermatHeight26.excluded_heights hn ov form (by decide)
  · exact FermatHeight27.excluded_heights hn ov form (by decide)
  · exact FermatHeight28.excluded_heights hn ov form (by decide)
  · exact FermatHeight29.excluded_heights hn ov form (by decide)
  · exact FermatHeight30.excluded_heights hn ov form (by decide)
  · exact FermatHeight31.excluded_heights hn ov form (by decide)
  · exact FermatHeight32.excluded_heights hn ov form (by decide)
  · exact FermatHeight36.excluded_heights hn ov form (by decide)
  · exact FermatHeight37.excluded_heights hn ov form (by decide)
  · exact FermatHeight38.excluded_heights hn ov form (by decide)
  · exact FermatHeight39.excluded_heights hn ov form (by decide)
  · exact FermatHeight40.excluded_heights hn ov form (by decide)
  · exact FermatHeight42.excluded_heights hn ov form (by decide)
  · exact FermatHeight43.excluded_heights hn ov form (by decide)
  · exact FermatHeight48.excluded_heights hn ov form (by decide)
  · exact FermatHeight52.excluded_heights hn ov form (by decide)
  · exact FermatHeight55.excluded_heights hn ov form (by decide)
  · exact FermatHeight58.excluded_heights hn ov form (by decide)
  · exact FermatHeight61.excluded_heights hn ov form (by decide)
  · exact FermatHeight62.excluded_heights hn ov form (by decide)
  · exact FermatHeight63.excluded_heights hn ov form (by decide)
  · exact FermatHeight64.excluded_heights hn ov form (by decide)
  · exact FermatHeight65.excluded_heights hn ov form (by decide)
  · exact FermatHeight66.excluded_heights hn ov form (by decide)

/-- Uniform exclusion inside the first 66 positive heights, including pure
dyadic exponents. No computational assumption is used. -/
theorem dyadic_height_shortlist {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n=2^e*v) (pos : 1≤e) (bound : e≤66) :
    e ∈ ({2,20,24,33,34,35,41,44,45,46,47,49,50,51,53,54,56,57,59,60} : Finset ℕ) := by
  have part : ∀ x : Fin 67, x.val≠0 → x.val ∈ ({1,3,4,5,6} : Finset ℕ) ∨
      x.val ∈ ({7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32,36,37,38,39,40,42,43,48,52,55,58,61,62,63,64,65,66} : Finset ℕ) ∨ x.val ∈ ({2,20,24,33,34,35,41,44,45,46,47,49,50,51,53,54,56,57,59,60} : Finset ℕ) := by decide +kernel
  rcases part ⟨e,by omega⟩ (by simpa using (show e ≠ 0 by omega)) with h|h|h
  · exact (old_height_exclusions hn ov form h).elim
  · exact (fermat_height_exclusions hn ov form h).elim
  · exact h

theorem mixed_even_shortlist_of_table (tableClosed : SevenWindow.searchClosed 57 4 ∅=true)
    {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v) (vmin : 2≤v)
    (form : padicValNat 2 n=2^e*v) (pos : 1≤e) :
    e ∈ ({2,20,24,33,34,35,41,44,45,46,47,49,50,51,53,54,56,57,59,60} : Finset ℕ) :=
  dyadic_height_shortlist hn ov form pos (mixed_even_height_of_table tableClosed hn ov vmin form)

/-- The completed seven-unit table excludes every positive mixed height
other than two, because all heights through seventeen are decided. -/
theorem mixed_even_only_four_of_table (tableClosed : SevenWindow.searchClosed 57 4 ∅=true)
    {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v) (vmin : 2≤v)
    (form : padicValNat 2 n=2^e*v) (pos : 1≤e) : e=2 := by
  have bound := mixed_even_height_sharp_of_table tableClosed hn ov vmin form
  have options := dyadic_height_shortlist hn ov form pos (by omega)
  simp only [mem_insert,mem_singleton] at options
  omega

end Erdos1052SeedBudget
