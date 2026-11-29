import SeedBudget.SevenTableParts.Part0163

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2760 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,48991,119563,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,48991,119563,131071}) [{47,53,71,211,383,421,751,1531,6007,48991,119563,131071}] (by decide +kernel) ⟨hc2759,True.intro⟩

theorem hc2761 : searchClosed 45 16 {47,53,71,211,383,421,751,1531,6007,48991}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,383,421,751,1531,6007,48991}) [{47,53,71,211,383,421,751,1531,6007,48991},{47,53,71,211,383,421,751,1531,6007,48991,119563},{47,53,71,211,383,421,751,1531,6007,48991,131071},{47,53,71,211,383,421,751,1531,6007,48991,119563,131071}] (by decide +kernel) ⟨hc2748,hc2752,hc2756,hc2760,True.intro⟩

theorem hc2762 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,53887}=true := by decide +kernel

theorem hc2763 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,53887,434803}=true := by decide +kernel

theorem hc2764 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,53887,524287}=true := by decide +kernel

theorem hc2765 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,53887,434803,524287}=true := by decide +kernel

theorem hc2766 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,53887}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,53887}) [{47,53,71,211,383,421,751,1531,6007,53887},{47,53,71,211,383,421,751,1531,6007,53887,434803},{47,53,71,211,383,421,751,1531,6007,53887,524287},{47,53,71,211,383,421,751,1531,6007,53887,434803,524287}] (by decide +kernel) ⟨hc2762,hc2763,hc2764,hc2765,True.intro⟩

theorem hc2767 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,53887,195967}=true := by decide +kernel

theorem hc2768 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,53887}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,53887}) [{47,53,71,211,383,421,751,1531,6007,53887},{47,53,71,211,383,421,751,1531,6007,53887,195967}] (by decide +kernel) ⟨hc2766,hc2767,True.intro⟩

theorem hc2769 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,53887,107773}=true := by decide +kernel

theorem hc2770 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,53887,107773,434803}=true := by decide +kernel

theorem hc2771 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,53887,107773,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
