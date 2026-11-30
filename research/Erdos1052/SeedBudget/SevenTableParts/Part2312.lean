import SeedBudget.SevenTableParts.Part2311

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10701 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,3104887}=true := by decide +kernel
theorem hc10702 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,3448831}=true := by decide +kernel
theorem hc10703 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,3792367}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
