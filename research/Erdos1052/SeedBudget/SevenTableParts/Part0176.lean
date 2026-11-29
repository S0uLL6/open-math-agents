import SeedBudget.SevenTableParts.Part0175

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2892 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,53887,131071,195967}=true := by decide +kernel

theorem hc2893 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,131071,262111}=true := by decide +kernel

theorem hc2894 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,131071,262111,434803}=true := by decide +kernel

theorem hc2895 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,131071,262111,524221}=true := by decide +kernel

theorem hc2896 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,131071,262111,524287}=true := by decide +kernel

theorem hc2897 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,131071,262111,434803,524221}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
