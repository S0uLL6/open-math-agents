import SeedBudget.SevenTableParts.Part1347

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8583 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,388111,524287}=true := close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,388111,524287}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,388111,524287}] (by decide +kernel) ⟨hc8582,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
