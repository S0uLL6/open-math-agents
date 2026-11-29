import SeedBudget.SevenTableParts.Part1152

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8220s0 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,131071,144103}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
