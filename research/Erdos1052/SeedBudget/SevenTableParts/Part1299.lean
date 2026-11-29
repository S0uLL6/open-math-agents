import SeedBudget.SevenTableParts.Part1298

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8487 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887}=true := by decide +kernel

theorem hc8488 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,388111}=true := by decide +kernel

theorem hc8489 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
