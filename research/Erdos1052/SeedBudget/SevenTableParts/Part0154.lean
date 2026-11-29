import SeedBudget.SevenTableParts.Part0153

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2628 : searchClosed 46 15 {47,53,71,211,283,421,6143,8191,16381}=true := by decide +kernel

theorem hc2629 : searchClosed 46 15 {47,53,71,211,283,421,6143,8191,16381,24571}=true := by decide +kernel

theorem hc2630 : searchClosed 47 14 {47,53,71,211,283,421,6143,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,283,421,6143,8191,16381}) [{47,53,71,211,283,421,6143,8191,16381},{47,53,71,211,283,421,6143,8191,16381,24571}] (by decide +kernel) ⟨hc2628,hc2629,True.intro⟩

theorem hc2631 : searchClosed 48 13 {47,53,71,211,283,421,6143,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,421,6143,8191}) [{47,53,71,211,283,421,6143,8191},{47,53,71,211,283,421,6143,8191,16381}] (by decide +kernel) ⟨hc2627,hc2630,True.intro⟩

theorem hc2632 : searchClosed 48 13 {47,53,71,211,283,421,6791,8191}=true := by decide +kernel

theorem hc2633 : searchClosed 49 12 {47,53,71,211,283,421}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421},{47,53,71,211,283,421,5051},{47,53,71,211,283,421,6143},{47,53,71,211,283,421,6791},{47,53,71,211,283,421,8191},{47,53,71,211,283,421,5051,8191},{47,53,71,211,283,421,6143,8191},{47,53,71,211,283,421,6791,8191}] (by decide +kernel) ⟨hc2615,hc2616,hc2617,hc2618,hc2623,hc2624,hc2631,hc2632,True.intro⟩

theorem hc2634 : searchClosed 50 11 {47,53,71,211,283,421}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283,421}) [{47,53,71,211,283,421}] (by decide +kernel) ⟨hc2633,True.intro⟩

theorem hc2635 : searchClosed 48 13 {47,53,71,211,283,421,1697}=true := by decide +kernel

theorem hc2636 : searchClosed 47 14 {47,53,71,211,283,421,1697,8191}=true := by decide +kernel

theorem hc2637 : searchClosed 45 16 {47,53,71,211,283,421,1697,8191,16381}=true := by decide +kernel

theorem hc2638 : searchClosed 45 16 {47,53,71,211,283,421,1697,8191,16381,53887}=true := by decide +kernel

theorem hc2639 : searchClosed 46 15 {47,53,71,211,283,421,1697,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,283,421,1697,8191,16381}) [{47,53,71,211,283,421,1697,8191,16381},{47,53,71,211,283,421,1697,8191,16381,53887}] (by decide +kernel) ⟨hc2637,hc2638,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
