import SeedBudget.SevenTableParts.Part0162

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2748 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,48991}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,48991}) [{47,53,71,211,383,421,751,1531,6007,48991}] (by decide +kernel) ⟨hc2747,True.intro⟩

theorem hc2749 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,119563}=true := by decide +kernel

theorem hc2750 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,119563,524287}=true := by decide +kernel

theorem hc2751 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,48991,119563}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,48991,119563}) [{47,53,71,211,383,421,751,1531,6007,48991,119563},{47,53,71,211,383,421,751,1531,6007,48991,119563,524287}] (by decide +kernel) ⟨hc2749,hc2750,True.intro⟩

theorem hc2752 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,48991,119563}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,48991,119563}) [{47,53,71,211,383,421,751,1531,6007,48991,119563}] (by decide +kernel) ⟨hc2751,True.intro⟩

theorem hc2753 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,131071}=true := by decide +kernel

theorem hc2754 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,131071,524287}=true := by decide +kernel

theorem hc2755 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,48991,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,48991,131071}) [{47,53,71,211,383,421,751,1531,6007,48991,131071},{47,53,71,211,383,421,751,1531,6007,48991,131071,524287}] (by decide +kernel) ⟨hc2753,hc2754,True.intro⟩

theorem hc2756 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,48991,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,48991,131071}) [{47,53,71,211,383,421,751,1531,6007,48991,131071}] (by decide +kernel) ⟨hc2755,True.intro⟩

theorem hc2757 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,119563,131071}=true := by decide +kernel

theorem hc2758 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,48991,119563,131071,524287}=true := by decide +kernel

theorem hc2759 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,48991,119563,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,48991,119563,131071}) [{47,53,71,211,383,421,751,1531,6007,48991,119563,131071},{47,53,71,211,383,421,751,1531,6007,48991,119563,131071,524287}] (by decide +kernel) ⟨hc2757,hc2758,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
