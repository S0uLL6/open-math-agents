import SeedBudget.SevenTableParts.Part1168

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8286 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,144103,262111,388111}=true := by decide +kernel

theorem hc8287 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,144103,262111,524221}=true := by decide +kernel

theorem hc8288 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,144103,262111,524287}=true := by decide +kernel

theorem hc8289 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,144103,262111,388111,524221}=true := by decide +kernel

theorem hc8290 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,144103,262111,388111,524287}=true := by decide +kernel

theorem hc8291 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,144103,262111,524221,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
