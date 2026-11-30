import SeedBudget.SevenTableParts.Part2070

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10602 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,524287,776221,948091,1048447,1566847}=true := by decide +kernel
theorem hc10603 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,524287,776221,948091,1048447,2096893}=true := by decide +kernel
theorem hc10604 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,524287,776221,948091,1048447,1566847,2096893}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
