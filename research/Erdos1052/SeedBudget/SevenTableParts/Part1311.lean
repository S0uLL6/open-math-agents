import SeedBudget.SevenTableParts.Part1310

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8544 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111}=true := by decide +kernel

theorem hc8545 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,776221}=true := by decide +kernel

theorem hc8546 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111}=true := close_split (k:=41) (L:=19) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,388111,776221}] (by decide +kernel) ⟨hc8544,hc8545,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
