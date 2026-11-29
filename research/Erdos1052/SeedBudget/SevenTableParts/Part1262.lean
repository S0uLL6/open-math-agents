import SeedBudget.SevenTableParts.Part1261

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8442 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,144103}] (by decide +kernel) ⟨hc8420,hc8441,True.intro⟩

theorem hc8443 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071}=true := by decide +kernel

theorem hc8444 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,388111}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
