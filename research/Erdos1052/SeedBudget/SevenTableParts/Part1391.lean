import SeedBudget.SevenTableParts.Part1390

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8646 : searchClosed 36 25 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103}=true := by decide +kernel

theorem hc8647 : searchClosed 36 25 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,18445183}=true := by decide +kernel

theorem hc8648 : searchClosed 36 25 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,33292033}=true := by decide +kernel

theorem hc8649 : searchClosed 36 25 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,33548287}=true := by decide +kernel

theorem hc8650 : searchClosed 36 25 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,18445183,33292033}=true := by decide +kernel

theorem hc8651 : searchClosed 36 25 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,18445183,33548287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
