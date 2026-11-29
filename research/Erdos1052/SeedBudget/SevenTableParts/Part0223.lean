import SeedBudget.SevenTableParts.Part0222

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3066 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,524287}] (by decide +kernel) ⟨hc3060,hc3065,True.intro⟩

theorem hc3067 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773}] (by decide +kernel) ⟨hc3066,True.intro⟩

theorem hc3068 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
