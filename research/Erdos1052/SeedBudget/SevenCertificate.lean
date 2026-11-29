import SeedBudget.SevenCoverage

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset ForestSix

theorem window_requires_open {S : Finset ℕ} (hS : Admissible S)
    (lower : 2187*(2:ℚ)^64/(2048*(2^64+1))≤∏ p∈S,abundance p)
    (upper : (∏ p∈S,abundance p)*2048<2187+1/(gapDen:ℚ)) : searchClosed 57 4 ∅=false := by
  have init : S.filter (·≤2^4)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨m,b⟩ := mem_filter.mp h
    have pr := hS.prime p m
    have abs := hS.absent p m
    change p≤16 at b
    have table : ∀ v : Fin 17, v.val.Prime → v.val∈({2,3,5,7,11,13,17,23,31}:Finset ℕ) := by decide +kernel
    exact abs (table ⟨p,by omega⟩ pr)
  have fail := search_near hS (prefix_near hS lower upper) 57 4 (by decide) (by decide)
  rw [init] at fail
  exact fail

theorem two_sided_exclusion (tableClosed : searchClosed 57 4 ∅=true) {S : Finset ℕ} (hS : Admissible S)
    (lower : 2187*(2:ℚ)^64/(2048*(2^64+1))≤∏ p∈S,abundance p)
    (upper : (∏ p∈S,abundance p)*2048<2187+1/(gapDen:ℚ)) : False :=
  Bool.noConfusion (tableClosed.symm.trans (window_requires_open hS lower upper))

end SevenWindow
end Erdos1052SeedBudget
