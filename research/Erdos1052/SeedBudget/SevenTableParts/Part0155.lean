import SeedBudget.SevenTableParts.Part0154

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2640 : searchClosed 47 14 {47,53,71,211,283,421,1697,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,283,421,1697,8191,16381}) [{47,53,71,211,283,421,1697,8191,16381}] (by decide +kernel) ⟨hc2639,True.intro⟩

theorem hc2641 : searchClosed 48 13 {47,53,71,211,283,421,1697,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,421,1697,8191}) [{47,53,71,211,283,421,1697,8191},{47,53,71,211,283,421,1697,8191,16381}] (by decide +kernel) ⟨hc2636,hc2640,True.intro⟩

theorem hc2642 : searchClosed 49 12 {47,53,71,211,283,421,1697}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,421,1697}) [{47,53,71,211,283,421,1697},{47,53,71,211,283,421,1697,8191}] (by decide +kernel) ⟨hc2635,hc2641,True.intro⟩

theorem hc2643 : searchClosed 50 11 {47,53,71,211,283,421,1697}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283,421,1697}) [{47,53,71,211,283,421,1697}] (by decide +kernel) ⟨hc2642,True.intro⟩

theorem hc2644 : searchClosed 51 10 {47,53,71,211,283,421}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421},{47,53,71,211,283,421,1697}] (by decide +kernel) ⟨hc2634,hc2643,True.intro⟩

theorem hc2645 : searchClosed 52 9 {47,53,71,211,283,421}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421}] (by decide +kernel) ⟨hc2644,True.intro⟩

theorem hc2646 : searchClosed 48 13 {47,53,71,211,383,421}=true := by decide +kernel

theorem hc2647 : searchClosed 48 13 {47,53,71,211,383,421,6673}=true := by decide +kernel

theorem hc2648 : searchClosed 48 13 {47,53,71,211,383,421,8191}=true := by decide +kernel

theorem hc2649 : searchClosed 48 13 {47,53,71,211,383,421,6673,8191}=true := by decide +kernel

theorem hc2650 : searchClosed 49 12 {47,53,71,211,383,421}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,421}) [{47,53,71,211,383,421},{47,53,71,211,383,421,6673},{47,53,71,211,383,421,8191},{47,53,71,211,383,421,6673,8191}] (by decide +kernel) ⟨hc2646,hc2647,hc2648,hc2649,True.intro⟩

theorem hc2651 : searchClosed 50 11 {47,53,71,211,383,421}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,383,421}) [{47,53,71,211,383,421}] (by decide +kernel) ⟨hc2650,True.intro⟩

theorem hc2652 : searchClosed 48 13 {47,53,71,211,383,421,1531}=true := by decide +kernel

theorem hc2653 : searchClosed 48 13 {47,53,71,211,383,421,1531,6673}=true := by decide +kernel

theorem hc2654 : searchClosed 48 13 {47,53,71,211,383,421,1531,8191}=true := by decide +kernel

theorem hc2655 : searchClosed 48 13 {47,53,71,211,383,421,1531,6673,8191}=true := by decide +kernel

theorem hc2656 : searchClosed 49 12 {47,53,71,211,383,421,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,421,1531}) [{47,53,71,211,383,421,1531},{47,53,71,211,383,421,1531,6673},{47,53,71,211,383,421,1531,8191},{47,53,71,211,383,421,1531,6673,8191}] (by decide +kernel) ⟨hc2652,hc2653,hc2654,hc2655,True.intro⟩

theorem hc2657 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061}=true := by decide +kernel

theorem hc2658 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121}=true := by decide +kernel

theorem hc2659 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,12241}=true := by decide +kernel

theorem hc2660 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061,6121}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,1531,3061,6121}) [{47,53,71,211,383,421,1531,3061,6121},{47,53,71,211,383,421,1531,3061,6121,12241}] (by decide +kernel) ⟨hc2658,hc2659,True.intro⟩

theorem hc2661 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061,6673}=true := by decide +kernel

theorem hc2662 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061,8191}=true := by decide +kernel

theorem hc2663 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,6673}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
