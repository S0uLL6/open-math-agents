import SeedBudget.SevenTableParts.Part0872

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6627 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,131071,144061,195967,388111,524287}=true := by decide +kernel

theorem hc6628 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,131071,144061,195967,388111,524287,776221}=true := by decide +kernel

theorem hc6629 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,131071,144061,195967,388111,524287,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
