import SeedBudget.SevenTableParts.Part1247

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8394 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,53887,131071}=true := by decide +kernel

theorem hc8395 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,53887,131071,388111}=true := by decide +kernel

theorem hc8396 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,53887,131071,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
