import SeedBudget.HalfWindow
import SeedBudget.HalfTable

namespace Erdos1052SeedBudget

open Finset ForestSix
namespace HalfForest

theorem absent_seventeen_half_exclusion {S : Finset ℕ} (hS : Admissible S) {u : ℕ} (large : 64≤u)
    (balance : (∏ p∈S,abundance p)*((2:ℚ)^u+1)*2048=2187*2^u) : False := by
  have init : S.filter (·≤2^4)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨m,b⟩ := mem_filter.mp h
    have pr := hS.prime p m
    have abs := hS.absent p m
    change p≤16 at b
    have table : ∀ v : Fin 17, v.val.Prime → v.val∈({2,3,5,7,11,13,17,23,31}:Finset ℕ) := by decide +kernel
    exact abs (table ⟨p,by omega⟩ pr)
  have open_ := search_open_of_actual hS large balance 29 4 (by decide)
  rw [init,finite_half_exclusion] at open_
  contradiction

end HalfForest

/-- If an odd registered exponent is a product of two distinct primes,
at least one of those primes is less than 64. -/
theorem odd_distinct_semiprime_has_small_factor {n p q : ℕ} (hn : RegisteredNumber n)
    (pp : p.Prime) (qp : q.Prime) (different : p≠q) (odd : Odd (padicValNat 2 n))
    (form : padicValNat 2 n=p*q) : min p q<64 := by
  by_contra! large
  obtain ⟨op,oq⟩ := Nat.odd_mul.mp (form ▸ odd)
  have ps : 64≤p := large.trans (min_le_left _ _)
  have qs : 64≤q := large.trans (min_le_right _ _)
  have f1 := proper_odd_subseed_balance hn (by omega : 6≤p) op oq qp.two_le form
  have swapped : padicValNat 2 n=q*p := by rw [form,mul_comm]
  have f2 := proper_odd_subseed_balance hn (by omega : 6≤q) oq op pp.two_le swapped
  have dj := coprime_odd_components_disjoint hn op oq ((Nat.coprime_primes pp qp).mpr different)
  by_cases m : 17∈seedComponent n (2^p+1)
  · have no := disjoint_left.mp dj m
    exact HalfForest.absent_seventeen_half_exclusion (HalfForest.component_admissible hn no f2.1) qs f2.2
  · exact HalfForest.absent_seventeen_half_exclusion (HalfForest.component_admissible hn m f1.1) ps f1.2

end Erdos1052SeedBudget
