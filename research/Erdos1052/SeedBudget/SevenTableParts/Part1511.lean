import SeedBudget.SevenTableParts.Part1510
import SeedBudget.SevenProductScan

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8826 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287}=true := by
  apply close_split (k:=41) (L:=19) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287}]
  · have budget : spent {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287} = 7 := by decide +kernel
    have avail : available {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287} = ( [127,191,3061,16381,107773,131071,144103,524287] : List ℕ).toFinset := by decide +kernel
    have included : candidates 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287} ⊆ {1048573} := by
      apply candidates_subset_productScan avail
      intro c hc
      rw [budget] at hc
      have cases : c = 0 := by omega
      subst c
      exact (productScan_cons (productScan_cons (by decide +kernel) (by decide +kernel)) (productScan_cons (by decide +kernel) (by decide +kernel)))
    have cover : ∀ T ∈ ({1048573} : Finset ℕ).powerset,
        inWindow 20 ({47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287} ∪ T)=true → {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287} ∪ T ∈ [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287}] := by decide +kernel
    intro T ht good
    exact cover T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans included)) good
  · exact ⟨hc8825,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
