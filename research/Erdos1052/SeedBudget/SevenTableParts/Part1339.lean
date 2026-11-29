import SeedBudget.SevenTableParts.Part1338

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8567 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,524287,4194271}=true := by
  apply close_split (k:=38) (L:=22) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,524287,4194271}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,524287,4194271}]
  · have c : candidates 22 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,524287,4194271}=∅ := by
      have a : available {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,524287,4194271}={127,191,3061,16381,53887,144103,524287,4194271} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,524287,4194271}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc8567s0,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
