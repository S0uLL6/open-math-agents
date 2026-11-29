import SeedBudget.SevenTableParts.Part1328

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8552 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,524287,1048573}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,524287,1048573}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,524287,1048573}]
  · have c : candidates 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,524287,1048573}=∅ := by
      have a : available {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,524287,1048573}={3061,16381,18013,53887,131071,388111,1048573} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,524287,1048573}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc8552s0,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
