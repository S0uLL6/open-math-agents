import SeedBudget.SevenTableParts.Part0156

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2676 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,6673,8191,16381}=true := by decide +kernel

theorem hc2677 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,6673,8191,12241,16381}=true := by decide +kernel

theorem hc2678 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061,6121,6673,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,1531,3061,6121,6673,8191}) [{47,53,71,211,383,421,1531,3061,6121,6673,8191},{47,53,71,211,383,421,1531,3061,6121,6673,8191,12241},{47,53,71,211,383,421,1531,3061,6121,6673,8191,16381},{47,53,71,211,383,421,1531,3061,6121,6673,8191,12241,16381}] (by decide +kernel) ⟨hc2674,hc2675,hc2676,hc2677,True.intro⟩

theorem hc2679 : searchClosed 49 12 {47,53,71,211,383,421,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,421,1531,3061}) [{47,53,71,211,383,421,1531,3061},{47,53,71,211,383,421,1531,3061,6121},{47,53,71,211,383,421,1531,3061,6673},{47,53,71,211,383,421,1531,3061,8191},{47,53,71,211,383,421,1531,3061,6121,6673},{47,53,71,211,383,421,1531,3061,6121,8191},{47,53,71,211,383,421,1531,3061,6673,8191},{47,53,71,211,383,421,1531,3061,6121,6673,8191}] (by decide +kernel) ⟨hc2657,hc2660,hc2661,hc2662,hc2665,hc2670,hc2673,hc2678,True.intro⟩

theorem hc2680 : searchClosed 50 11 {47,53,71,211,383,421,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,383,421,1531}) [{47,53,71,211,383,421,1531},{47,53,71,211,383,421,1531,3061}] (by decide +kernel) ⟨hc2656,hc2679,True.intro⟩

theorem hc2681 : searchClosed 51 10 {47,53,71,211,383,421}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,383,421}) [{47,53,71,211,383,421},{47,53,71,211,383,421,1531}] (by decide +kernel) ⟨hc2651,hc2680,True.intro⟩

theorem hc2682 : searchClosed 48 13 {47,53,71,211,383,421,751}=true := by decide +kernel

theorem hc2683 : searchClosed 48 13 {47,53,71,211,383,421,751,6007}=true := by decide +kernel

theorem hc2684 : searchClosed 47 14 {47,53,71,211,383,421,751,8191}=true := by decide +kernel

theorem hc2685 : searchClosed 47 14 {47,53,71,211,383,421,751,8191,16381}=true := by decide +kernel

theorem hc2686 : searchClosed 48 13 {47,53,71,211,383,421,751,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,751,8191}) [{47,53,71,211,383,421,751,8191},{47,53,71,211,383,421,751,8191,16381}] (by decide +kernel) ⟨hc2684,hc2685,True.intro⟩

theorem hc2687 : searchClosed 47 14 {47,53,71,211,383,421,751,6007,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
