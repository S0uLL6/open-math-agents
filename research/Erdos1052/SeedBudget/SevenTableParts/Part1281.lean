import SeedBudget.SevenTableParts.Part1280

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8464 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103}=true := by
  apply close_split (k:=41) (L:=19) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103,862207}]
  · have c : candidates 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103}={862207} := by
      have a : available {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103}={127,191,421,3061,16381,131071,144103} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc8464s0,hc8464s1,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
