import SeedBudget.SevenTableParts.Part1958
import SeedBudget.SevenProductScan

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10211 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847}=true := by
  apply close_split (k:=39) (L:=21) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847,4194271}]
  · have budget : spent {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847} = 7 := by decide +kernel
    have avail : available {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847} = ( [127,191,563,131071,862207,1048447,1048573,1566847] : List ℕ).toFinset := by decide +kernel
    have included : candidates 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847} ⊆ {4194271} := by
      apply candidates_subset_productScan avail
      intro c hc
      rw [budget] at hc
      have cases : c = 0 := by omega
      subst c
      exact (productScan_cons (productScan_cons (by decide +kernel) (by decide +kernel)) (productScan_cons (by decide +kernel) (by decide +kernel)))
    have cover : ∀ T ∈ ({4194271} : Finset ℕ).powerset,
        inWindow 22 ({47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847} ∪ T)=true → {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847} ∪ T ∈ [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1048447,1048573,1566847,4194271}] := by decide +kernel
    intro T ht good
    exact cover T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans included)) good
  · exact ⟨hc10211s0,hc10211s1,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
