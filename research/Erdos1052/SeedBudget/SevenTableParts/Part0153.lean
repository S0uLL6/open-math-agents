import SeedBudget.SevenTableParts.Part0152

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2616 : searchClosed 48 13 {47,53,71,211,283,421,5051}=true := by decide +kernel

theorem hc2617 : searchClosed 48 13 {47,53,71,211,283,421,6143}=true := by decide +kernel

theorem hc2618 : searchClosed 48 13 {47,53,71,211,283,421,6791}=true := by decide +kernel

theorem hc2619 : searchClosed 47 14 {47,53,71,211,283,421,8191}=true := by decide +kernel

theorem hc2620 : searchClosed 47 14 {47,53,71,211,283,421,8191,10103}=true := by decide +kernel

theorem hc2621 : searchClosed 47 14 {47,53,71,211,283,421,8191,16381}=true := by decide +kernel

theorem hc2622 : searchClosed 47 14 {47,53,71,211,283,421,8191,10103,16381}=true := by decide +kernel

theorem hc2623 : searchClosed 48 13 {47,53,71,211,283,421,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,421,8191}) [{47,53,71,211,283,421,8191},{47,53,71,211,283,421,8191,10103},{47,53,71,211,283,421,8191,16381},{47,53,71,211,283,421,8191,10103,16381}] (by decide +kernel) ⟨hc2619,hc2620,hc2621,hc2622,True.intro⟩

theorem hc2624 : searchClosed 48 13 {47,53,71,211,283,421,5051,8191}=true := by decide +kernel

theorem hc2625 : searchClosed 46 15 {47,53,71,211,283,421,6143,8191}=true := by decide +kernel

theorem hc2626 : searchClosed 46 15 {47,53,71,211,283,421,6143,8191,24571}=true := by decide +kernel

theorem hc2627 : searchClosed 47 14 {47,53,71,211,283,421,6143,8191}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,283,421,6143,8191}) [{47,53,71,211,283,421,6143,8191},{47,53,71,211,283,421,6143,8191,24571}] (by decide +kernel) ⟨hc2625,hc2626,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
