import SeedBudget.SevenTableParts.Part0177

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2904 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,53887,107773,131071}=true := by decide +kernel

theorem hc2905 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,53887,107773,131071,195967}=true := by decide +kernel

theorem hc2906 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,107773,131071,262111}=true := by decide +kernel

theorem hc2907 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,107773,131071,262111,434803}=true := by decide +kernel

theorem hc2908 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,107773,131071,262111,524221}=true := by decide +kernel

theorem hc2909 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,107773,131071,262111,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
