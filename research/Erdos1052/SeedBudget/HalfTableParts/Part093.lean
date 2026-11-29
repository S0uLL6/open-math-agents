import SeedBudget.HalfTableParts.Part092

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1692 : searchClosed 19 14 {47,53,71,127,283,3391,6781}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,3391,6781}) [{47,53,71,127,283,3391,6781}] (by decide +kernel) ⟨hc1691,True.intro⟩

theorem hc1693 : searchClosed 20 13 {47,53,71,127,283,3391,6781}=true := close_split (k:=19) (L:=13) (P:={47,53,71,127,283,3391,6781}) [{47,53,71,127,283,3391,6781}] (by decide +kernel) ⟨hc1692,True.intro⟩

theorem hc1694 : searchClosed 16 17 {47,53,71,127,283,3391,8191}=true := by decide +kernel

theorem hc1695 : searchClosed 15 18 {47,53,71,127,283,3391,8191,71881}=true := by decide +kernel

theorem hc1696 : searchClosed 15 18 {47,53,71,127,283,3391,8191,71881,262111}=true := by decide +kernel

theorem hc1697 : searchClosed 16 17 {47,53,71,127,283,3391,8191,71881}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,71881}) [{47,53,71,127,283,3391,8191,71881},{47,53,71,127,283,3391,8191,71881,262111}] (by decide +kernel) ⟨hc1695,hc1696,True.intro⟩

theorem hc1698 : searchClosed 15 18 {47,53,71,127,283,3391,8191,131071}=true := by decide +kernel

theorem hc1699 : searchClosed 15 18 {47,53,71,127,283,3391,8191,131071,262111}=true := by decide +kernel

theorem hc1700 : searchClosed 16 17 {47,53,71,127,283,3391,8191,131071}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,131071}) [{47,53,71,127,283,3391,8191,131071},{47,53,71,127,283,3391,8191,131071,262111}] (by decide +kernel) ⟨hc1698,hc1699,True.intro⟩

theorem hc1701 : searchClosed 15 18 {47,53,71,127,283,3391,8191,71881,131071}=true := by decide +kernel

theorem hc1702 : searchClosed 15 18 {47,53,71,127,283,3391,8191,71881,131071,262111}=true := by decide +kernel

theorem hc1703 : searchClosed 16 17 {47,53,71,127,283,3391,8191,71881,131071}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,71881,131071}) [{47,53,71,127,283,3391,8191,71881,131071},{47,53,71,127,283,3391,8191,71881,131071,262111}] (by decide +kernel) ⟨hc1701,hc1702,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
