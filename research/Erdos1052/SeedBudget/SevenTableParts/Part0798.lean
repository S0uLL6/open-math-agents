import SeedBudget.SevenTableParts.Part0797

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6474 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,72031,144061}=true := by decide +kernel

theorem hc6475 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,72031,144061,388111}=true := by decide +kernel

theorem hc6476 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,72031,144061,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
