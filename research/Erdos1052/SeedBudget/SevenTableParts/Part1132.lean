import SeedBudget.SevenTableParts.Part1131

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8175 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071,262111}=true := by decide +kernel

theorem hc8176 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071,262111,388111}=true := by decide +kernel

theorem hc8177 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887,131071,262111,524221}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
