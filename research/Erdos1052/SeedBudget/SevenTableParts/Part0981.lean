import SeedBudget.SevenTableParts.Part0980

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6780s0 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,131071,144061,388111,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
