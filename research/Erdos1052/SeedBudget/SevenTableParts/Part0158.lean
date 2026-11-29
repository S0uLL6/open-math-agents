import SeedBudget.SevenTableParts.Part0157

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2688 : searchClosed 45 16 {47,53,71,211,383,421,751,6007,8191,16381}=true := by decide +kernel

theorem hc2689 : searchClosed 45 16 {47,53,71,211,383,421,751,6007,8191,16381,53887}=true := by decide +kernel

theorem hc2690 : searchClosed 46 15 {47,53,71,211,383,421,751,6007,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,383,421,751,6007,8191,16381}) [{47,53,71,211,383,421,751,6007,8191,16381},{47,53,71,211,383,421,751,6007,8191,16381,53887}] (by decide +kernel) ⟨hc2688,hc2689,True.intro⟩

theorem hc2691 : searchClosed 47 14 {47,53,71,211,383,421,751,6007,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,383,421,751,6007,8191,16381}) [{47,53,71,211,383,421,751,6007,8191,16381}] (by decide +kernel) ⟨hc2690,True.intro⟩

theorem hc2692 : searchClosed 48 13 {47,53,71,211,383,421,751,6007,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,751,6007,8191}) [{47,53,71,211,383,421,751,6007,8191},{47,53,71,211,383,421,751,6007,8191,16381}] (by decide +kernel) ⟨hc2687,hc2691,True.intro⟩

theorem hc2693 : searchClosed 49 12 {47,53,71,211,383,421,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,421,751}) [{47,53,71,211,383,421,751},{47,53,71,211,383,421,751,6007},{47,53,71,211,383,421,751,8191},{47,53,71,211,383,421,751,6007,8191}] (by decide +kernel) ⟨hc2682,hc2683,hc2686,hc2692,True.intro⟩

theorem hc2694 : searchClosed 50 11 {47,53,71,211,383,421,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,383,421,751}) [{47,53,71,211,383,421,751}] (by decide +kernel) ⟨hc2693,True.intro⟩

theorem hc2695 : searchClosed 44 17 {47,53,71,211,383,421,751,1531}=true := by decide +kernel

theorem hc2696 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,119563}=true := by decide +kernel

theorem hc2697 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,131071}=true := by decide +kernel

theorem hc2698 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,119563,131071}=true := by decide +kernel

theorem hc2699 : searchClosed 45 16 {47,53,71,211,383,421,751,1531}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,383,421,751,1531}) [{47,53,71,211,383,421,751,1531},{47,53,71,211,383,421,751,1531,119563},{47,53,71,211,383,421,751,1531,131071},{47,53,71,211,383,421,751,1531,119563,131071}] (by decide +kernel) ⟨hc2695,hc2696,hc2697,hc2698,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
