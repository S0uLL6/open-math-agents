import SeedBudget.SevenTableParts.Part1268

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8450 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,524287,862207}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,524287,862207}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,524287,862207},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,524287,862207,1724413}]
  · have c : candidates 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,524287,862207}={1724413} := by
      have a : available {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,524287,862207}={127,191,3061,16381,18013,131071,524287,862207} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,524287,862207}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc8450s0,hc8450s1,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
