import SeedBudget.SevenTableParts.Part1789
import SeedBudget.SevenProductScan

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10107 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207}=true := by
  apply close_split (k:=39) (L:=21) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,3109213},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,4194271},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,3109213,4194271}]
  · have budget : spent {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} = 7 := by decide +kernel
    have avail : available {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} = ( [127,191,563,8191,12241,131071,524287,862207] : List ℕ).toFinset := by decide +kernel
    have included : candidates 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} ⊆ {3109213,4194271} := by
      apply candidates_subset_productScan avail
      intro c hc
      rw [budget] at hc
      have cases : c = 0 := by omega
      subst c
      exact (productScan_cons (productScan_cons (by decide +kernel) (by decide +kernel)) (productScan_cons (by decide +kernel) (by decide +kernel)))
    have cover : ∀ T ∈ ({3109213,4194271} : Finset ℕ).powerset,
        inWindow 22 ({47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} ∪ T)=true → {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207} ∪ T ∈ [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,3109213},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,4194271},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,524287,862207,3109213,4194271}] := by decide +kernel
    intro T ht good
    exact cover T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans included)) good
  · exact ⟨hc10107s0,hc10107s1,hc10107s2,hc10107s3,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
