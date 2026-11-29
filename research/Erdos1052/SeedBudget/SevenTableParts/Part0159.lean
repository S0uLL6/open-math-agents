import SeedBudget.SevenTableParts.Part0158

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2700 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991}=true := by decide +kernel

theorem hc2701 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991,119563}=true := by decide +kernel

theorem hc2702 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991,131071}=true := by decide +kernel

theorem hc2703 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991,119563,131071}=true := by decide +kernel

theorem hc2704 : searchClosed 45 16 {47,53,71,211,383,421,751,1531,48991}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,383,421,751,1531,48991}) [{47,53,71,211,383,421,751,1531,48991},{47,53,71,211,383,421,751,1531,48991,119563},{47,53,71,211,383,421,751,1531,48991,131071},{47,53,71,211,383,421,751,1531,48991,119563,131071}] (by decide +kernel) ⟨hc2700,hc2701,hc2702,hc2703,True.intro⟩

theorem hc2705 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,53887}=true := by decide +kernel

theorem hc2706 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,53887,107773}=true := by decide +kernel

theorem hc2707 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,53887,131071}=true := by decide +kernel

theorem hc2708 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,53887,107773,131071}=true := by decide +kernel

theorem hc2709 : searchClosed 45 16 {47,53,71,211,383,421,751,1531,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,383,421,751,1531,53887}) [{47,53,71,211,383,421,751,1531,53887},{47,53,71,211,383,421,751,1531,53887,107773},{47,53,71,211,383,421,751,1531,53887,131071},{47,53,71,211,383,421,751,1531,53887,107773,131071}] (by decide +kernel) ⟨hc2705,hc2706,hc2707,hc2708,True.intro⟩

theorem hc2710 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991,53887}=true := by decide +kernel

theorem hc2711 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,48991,53887,107773}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
