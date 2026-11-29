import SeedBudget.SevenTableParts.Part0167

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2802 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,53887,131071,524287}=true := by decide +kernel

theorem hc2803 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,48991,53887,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,48991,53887,131071}) [{47,53,71,211,383,421,751,1531,6007,48991,53887,131071},{47,53,71,211,383,421,751,1531,6007,48991,53887,131071,524287}] (by decide +kernel) ⟨hc2801,hc2802,True.intro⟩

theorem hc2804 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,48991,53887,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,48991,53887,131071}) [{47,53,71,211,383,421,751,1531,6007,48991,53887,131071}] (by decide +kernel) ⟨hc2803,True.intro⟩

theorem hc2805 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,53887,107773,131071}=true := by decide +kernel

theorem hc2806 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,6007,48991,53887,107773,131071,524287}=true := by decide +kernel

theorem hc2807 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,6007,48991,53887,107773,131071,524287,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
