import SeedBudget.SevenTableParts.Part1549
import SeedBudget.SevenProductScan

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8910 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,524287,783487,1048447}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,524287,783487,1048447}) []
  · have budget : spent {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,524287,783487,1048447} = 7 := by decide +kernel
    have avail : available {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,524287,783487,1048447} = ( [127,191,563,107773,131071,524287,783487,1048447] : List ℕ).toFinset := by decide +kernel
    have included : candidates 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,524287,783487,1048447} ⊆ {2096893} := by
      apply candidates_subset_productScan avail
      intro c hc
      rw [budget] at hc
      have cases : c = 0 := by omega
      subst c
      exact (productScan_cons (productScan_cons (by decide +kernel) (by decide +kernel)) (productScan_cons (by decide +kernel) (by decide +kernel)))
    have cover : ∀ T ∈ ({2096893} : Finset ℕ).powerset,
        inWindow 21 ({47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,524287,783487,1048447} ∪ T)=true → {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,524287,783487,1048447} ∪ T ∈ [] := by decide +kernel
    intro T ht good
    exact cover T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans included)) good
  · exact True.intro
end SevenWindow
end Erdos1052SeedBudget
