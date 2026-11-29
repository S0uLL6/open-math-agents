import SeedBudget.SevenTableParts.Part0185

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2964 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,131071,434803}=true := by decide +kernel

theorem hc2965 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,131071,524287}=true := by decide +kernel

theorem hc2966 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,131071,434803,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
