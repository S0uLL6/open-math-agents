import SeedBudget.SevenTableParts.Part1690

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9904 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,1048447,2096893}=true := by decide +kernel
theorem hc9905 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,1048447,2096893,3109213}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
