import SeedBudget.SevenTableParts.Part0160

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2724 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,119563,195967}=true := by decide +kernel

theorem hc2725 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,119563,195967,524287}=true := by decide +kernel

theorem hc2726 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,119563,195967}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,119563,195967}) [{47,53,71,211,383,421,751,1531,6007,119563,195967},{47,53,71,211,383,421,751,1531,6007,119563,195967,524287}] (by decide +kernel) ⟨hc2724,hc2725,True.intro⟩

theorem hc2727 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,6007,119563}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,6007,119563}) [{47,53,71,211,383,421,751,1531,6007,119563},{47,53,71,211,383,421,751,1531,6007,119563,195967}] (by decide +kernel) ⟨hc2723,hc2726,True.intro⟩

theorem hc2728 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,131071}=true := by decide +kernel

theorem hc2729 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,131071,434803}=true := by decide +kernel

theorem hc2730 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,131071,524287}=true := by decide +kernel

theorem hc2731 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,131071,434803,524287}=true := by decide +kernel

theorem hc2732 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,131071}) [{47,53,71,211,383,421,751,1531,6007,131071},{47,53,71,211,383,421,751,1531,6007,131071,434803},{47,53,71,211,383,421,751,1531,6007,131071,524287},{47,53,71,211,383,421,751,1531,6007,131071,434803,524287}] (by decide +kernel) ⟨hc2728,hc2729,hc2730,hc2731,True.intro⟩

theorem hc2733 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,131071,195967}=true := by decide +kernel

theorem hc2734 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,6007,131071,195967,524287}=true := by decide +kernel

theorem hc2735 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,6007,131071,195967}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,6007,131071,195967}) [{47,53,71,211,383,421,751,1531,6007,131071,195967},{47,53,71,211,383,421,751,1531,6007,131071,195967,524287}] (by decide +kernel) ⟨hc2733,hc2734,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
