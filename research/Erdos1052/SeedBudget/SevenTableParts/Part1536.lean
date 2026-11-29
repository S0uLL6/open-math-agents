import SeedBudget.SevenTableParts.Part1535
import SeedBudget.SevenProductScan

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8886 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071}=true := by
  apply close_split (k:=42) (L:=18) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071,388111},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071,524287},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071,388111,524287}]
  · have budget : spent {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071} = 7 := by decide +kernel
    have avail : available {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071} = ( [127,191,563,6121,8191,53887,131071] : List ℕ).toFinset := by decide +kernel
    have included : candidates 18 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071} ⊆ {388111,524287} := by
      apply candidates_subset_productScan avail
      intro c hc
      rw [budget] at hc
      have cases : c = 0 := by omega
      subst c
      exact (by decide +kernel)
    have cover : ∀ T ∈ ({388111,524287} : Finset ℕ).powerset,
        inWindow 19 ({47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071} ∪ T)=true → {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071} ∪ T ∈ [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071,388111},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071,524287},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,131071,388111,524287}] := by decide +kernel
    intro T ht good
    exact cover T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans included)) good
  · exact ⟨hc8886s0,hc8886s1,hc8886s2,hc8886s3,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
