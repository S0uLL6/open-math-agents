import SeedBudget.SevenTableParts.Part0201

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3036 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,131071,434803,524287}=true := by decide +kernel

theorem hc3037 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,53887,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,53887,131071}) [{47,53,71,211,383,421,751,1531,8191,16381,53887,131071},{47,53,71,211,383,421,751,1531,8191,16381,53887,131071,434803},{47,53,71,211,383,421,751,1531,8191,16381,53887,131071,524287},{47,53,71,211,383,421,751,1531,8191,16381,53887,131071,434803,524287}] (by decide +kernel) ⟨hc3033,hc3034,hc3035,hc3036,True.intro⟩

theorem hc3038 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,131071,195967}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
