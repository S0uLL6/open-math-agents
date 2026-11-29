import SeedBudget.SevenTableParts.Part0166

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2796 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,48991,53887}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,48991,53887}) [{47,53,71,211,383,421,751,1531,6007,48991,53887}] (by decide +kernel) ⟨hc2795,True.intro⟩

theorem hc2797 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,53887,107773}=true := by decide +kernel

theorem hc2798 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,53887,107773,524287}=true := by decide +kernel

theorem hc2799 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,48991,53887,107773}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,48991,53887,107773}) [{47,53,71,211,383,421,751,1531,6007,48991,53887,107773},{47,53,71,211,383,421,751,1531,6007,48991,53887,107773,524287}] (by decide +kernel) ⟨hc2797,hc2798,True.intro⟩

theorem hc2800 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,48991,53887,107773}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,48991,53887,107773}) [{47,53,71,211,383,421,751,1531,6007,48991,53887,107773}] (by decide +kernel) ⟨hc2799,True.intro⟩

theorem hc2801 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,53887,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
