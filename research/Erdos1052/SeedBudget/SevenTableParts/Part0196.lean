import SeedBudget.SevenTableParts.Part0195

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3030 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773,195967,524287}=true := by decide +kernel

theorem hc3031 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773,195967}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,53887,107773,195967}) [{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,195967},{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,195967,524287}] (by decide +kernel) ⟨hc3029,hc3030,True.intro⟩

theorem hc3032 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381,53887,107773}) [{47,53,71,211,383,421,751,1531,8191,16381,53887,107773},{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,195967}] (by decide +kernel) ⟨hc3028,hc3031,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
