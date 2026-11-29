import SeedBudget.SevenTableParts.Part0707

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6292 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,53887,72031,131071,262111}=true := by decide +kernel

theorem hc6293 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,53887,72031,131071,262111,388111}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
