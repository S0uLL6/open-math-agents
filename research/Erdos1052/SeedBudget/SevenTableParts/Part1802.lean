import SeedBudget.SevenTableParts.Part1801
import SeedBudget.SevenProductScan

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10111 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1566847},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1724413},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1566847,1724413}]
  · have budget : spent {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} = 7 := by decide +kernel
    have avail : available {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} = ( [127,191,563,8191,12241,131071,524287,862207] : List ℕ).toFinset := by decide +kernel
    have included : candidates 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} ⊆ {1566847,1724413} := by
      apply candidates_subset_productScan avail
      intro c hc
      rw [budget] at hc
      have cases : c = 0 := by omega
      subst c
      exact (productScan_cons (productScan_cons (by decide +kernel) (by decide +kernel)) (productScan_cons (by decide +kernel) (by decide +kernel)))
    have cover : ∀ T ∈ ({1566847,1724413} : Finset ℕ).powerset,
        inWindow 21 ({47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} ∪ T)=true → {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} ∪ T ∈ [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1566847},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1724413},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,1566847,1724413}] := by decide +kernel
    intro T ht good
    exact cover T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans included)) good
  · exact ⟨hc10107,hc10108,hc10109,hc10110,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
