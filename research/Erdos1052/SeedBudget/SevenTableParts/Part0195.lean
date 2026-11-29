import SeedBudget.SevenTableParts.Part0194

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3024 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773}=true := by decide +kernel

theorem hc3025 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773,434803}=true := by decide +kernel

theorem hc3026 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773,524287}=true := by decide +kernel

theorem hc3027 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773,434803,524287}=true := by decide +kernel

theorem hc3028 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,53887,107773}) [{47,53,71,211,383,421,751,1531,8191,16381,53887,107773},{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,434803},{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,524287},{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,434803,524287}] (by decide +kernel) ⟨hc3024,hc3025,hc3026,hc3027,True.intro⟩

theorem hc3029 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773,195967}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
