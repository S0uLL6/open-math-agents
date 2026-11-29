import SeedBudget.SevenTableParts.Part0181

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2934 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,48991,53887,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,48991,53887,131071}) [{47,53,71,211,383,421,751,1531,8191,48991,53887,131071},{47,53,71,211,383,421,751,1531,8191,48991,53887,131071,262111}] (by decide +kernel) ⟨hc2928,hc2933,True.intro⟩

theorem hc2935 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071}=true := by decide +kernel

theorem hc2936 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
