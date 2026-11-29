import SeedBudget.SevenTableParts.Part1130

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8174 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071}=true := by
  apply close_split (k:=42) (L:=18) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071,388111},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071,524287},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071,388111,524287}]
  · have c : candidates 18 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071}={388111,524287} := by
      have a : available {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071}={127,191,3061,8191,9007,53887,131071} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc8174s0,hc8174s1,hc8174s2,hc8174s3,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
