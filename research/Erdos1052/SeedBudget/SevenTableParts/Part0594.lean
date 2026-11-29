import SeedBudget.SevenTableParts.Part0593

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6049 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071}=true := by
  apply close_split (k:=42) (L:=18) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071}) [{47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071},{47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071,388111},{47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071,524287},{47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071,388111,524287}]
  · have c : candidates 18 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071}={388111,524287} := by
      have a : available {47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071}={127,191,1531,2251,8191,53887,131071} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,2251,8191,53887,131071}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc6049s0,hc6049s1,hc6049s2,hc6049s3,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
