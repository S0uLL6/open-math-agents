import SeedBudget.SevenTableParts.Part1572

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8948 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,262111,388111,524221,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
