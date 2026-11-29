import SeedBudget.SevenTableParts.Part0563

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5933 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071}=true := by
  apply close_split (k:=42) (L:=18) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071}) [{47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071},{47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071,388111},{47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071,524287},{47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071,388111,524287}]
  · have c : candidates 18 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071}={388111,524287} := by
      have a : available {47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071}={127,191,421,2251,8191,48991,131071} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,2251,8191,48991,131071}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc5933s0,hc5933s1,hc5933s2,hc5933s3,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
