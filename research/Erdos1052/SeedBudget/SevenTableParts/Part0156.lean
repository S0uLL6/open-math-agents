import SeedBudget.SevenTableParts.Part0155

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2664 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,6673,12241}=true := by decide +kernel

theorem hc2665 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061,6121,6673}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,1531,3061,6121,6673}) [{47,53,71,211,383,421,1531,3061,6121,6673},{47,53,71,211,383,421,1531,3061,6121,6673,12241}] (by decide +kernel) ⟨hc2663,hc2664,True.intro⟩

theorem hc2666 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,8191}=true := by decide +kernel

theorem hc2667 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc2668 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc2669 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc2670 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061,6121,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,1531,3061,6121,8191}) [{47,53,71,211,383,421,1531,3061,6121,8191},{47,53,71,211,383,421,1531,3061,6121,8191,12241},{47,53,71,211,383,421,1531,3061,6121,8191,16381},{47,53,71,211,383,421,1531,3061,6121,8191,12241,16381}] (by decide +kernel) ⟨hc2666,hc2667,hc2668,hc2669,True.intro⟩

theorem hc2671 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6673,8191}=true := by decide +kernel

theorem hc2672 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6673,8191,16381}=true := by decide +kernel

theorem hc2673 : searchClosed 48 13 {47,53,71,211,383,421,1531,3061,6673,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,1531,3061,6673,8191}) [{47,53,71,211,383,421,1531,3061,6673,8191},{47,53,71,211,383,421,1531,3061,6673,8191,16381}] (by decide +kernel) ⟨hc2671,hc2672,True.intro⟩

theorem hc2674 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,6673,8191}=true := by decide +kernel

theorem hc2675 : searchClosed 47 14 {47,53,71,211,383,421,1531,3061,6121,6673,8191,12241}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
