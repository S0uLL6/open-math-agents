import SeedBudget.SevenTableParts.Part2183
import SeedBudget.SevenProductScan

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10662 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573}]
  · have budget : spent {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573} = 7 := by decide +kernel
    have avail : available {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573} = ( [127,191,421,563,8191,131071,783421,1048573] : List ℕ).toFinset := by decide +kernel
    have included : candidates 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573} ⊆ ∅ := by
      apply candidates_subset_productScan avail
      intro c hc
      rw [budget] at hc
      have cases : c = 0 := by omega
      subst c
      exact (productScan_cons (productScan_cons (by decide +kernel) (by decide +kernel)) (productScan_cons (by decide +kernel) (by decide +kernel)))
    have cover : ∀ T ∈ (∅ : Finset ℕ).powerset,
        inWindow 21 ({47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573} ∪ T)=true → {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573} ∪ T ∈ [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048573}] := by decide +kernel
    intro T ht good
    exact cover T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans included)) good
  · exact ⟨hc10661,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
