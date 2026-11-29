import SeedBudget.SevenTableParts.Part1184

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8310 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,262111,388111}=true := by decide +kernel

theorem hc8311 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,262111,524221}=true := by decide +kernel

theorem hc8312 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,262111,524287}=true := by decide +kernel

theorem hc8313 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,262111,388111,524221}=true := by decide +kernel

theorem hc8314 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,262111,388111,524287}=true := by decide +kernel

theorem hc8315 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,262111,524221,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
