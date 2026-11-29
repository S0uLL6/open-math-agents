import SeedBudget.SevenTableParts.Part0159

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2712 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991,53887,131071}=true := by decide +kernel

theorem hc2713 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991,53887,107773,131071}=true := by decide +kernel

theorem hc2714 : searchClosed 45 16 {47,53,71,211,383,421,751,1531,48991,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,383,421,751,1531,48991,53887}) [{47,53,71,211,383,421,751,1531,48991,53887},{47,53,71,211,383,421,751,1531,48991,53887,107773},{47,53,71,211,383,421,751,1531,48991,53887,131071},{47,53,71,211,383,421,751,1531,48991,53887,107773,131071}] (by decide +kernel) ⟨hc2710,hc2711,hc2712,hc2713,True.intro⟩

theorem hc2715 : searchClosed 46 15 {47,53,71,211,383,421,751,1531}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,383,421,751,1531}) [{47,53,71,211,383,421,751,1531},{47,53,71,211,383,421,751,1531,48991},{47,53,71,211,383,421,751,1531,53887},{47,53,71,211,383,421,751,1531,48991,53887}] (by decide +kernel) ⟨hc2699,hc2704,hc2709,hc2714,True.intro⟩

theorem hc2716 : searchClosed 47 14 {47,53,71,211,383,421,751,1531}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,383,421,751,1531}) [{47,53,71,211,383,421,751,1531}] (by decide +kernel) ⟨hc2715,True.intro⟩

theorem hc2717 : searchClosed 48 13 {47,53,71,211,383,421,751,1531}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,751,1531}) [{47,53,71,211,383,421,751,1531}] (by decide +kernel) ⟨hc2716,True.intro⟩

theorem hc2718 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007}=true := by decide +kernel

theorem hc2719 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,195967}=true := by decide +kernel

theorem hc2720 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007}) [{47,53,71,211,383,421,751,1531,6007},{47,53,71,211,383,421,751,1531,6007,195967}] (by decide +kernel) ⟨hc2718,hc2719,True.intro⟩

theorem hc2721 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,119563}=true := by decide +kernel

theorem hc2722 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,119563,524287}=true := by decide +kernel

theorem hc2723 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,119563}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,119563}) [{47,53,71,211,383,421,751,1531,6007,119563},{47,53,71,211,383,421,751,1531,6007,119563,524287}] (by decide +kernel) ⟨hc2721,hc2722,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
