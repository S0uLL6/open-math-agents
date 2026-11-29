import SeedBudget.HalfTableParts.Part091

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1680 : searchClosed 16 17 {47,53,71,127,283,3391,6781}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,6781}) [{47,53,71,127,283,3391,6781},{47,53,71,127,283,3391,6781,216991}] (by decide +kernel) ⟨hc1678,hc1679,True.intro⟩

theorem hc1681 : searchClosed 15 18 {47,53,71,127,283,3391,6781,71881}=true := by decide +kernel

theorem hc1682 : searchClosed 15 18 {47,53,71,127,283,3391,6781,71881,216991}=true := by decide +kernel

theorem hc1683 : searchClosed 16 17 {47,53,71,127,283,3391,6781,71881}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,6781,71881}) [{47,53,71,127,283,3391,6781,71881},{47,53,71,127,283,3391,6781,71881,216991}] (by decide +kernel) ⟨hc1681,hc1682,True.intro⟩

theorem hc1684 : searchClosed 15 18 {47,53,71,127,283,3391,6781,131071}=true := by decide +kernel

theorem hc1685 : searchClosed 15 18 {47,53,71,127,283,3391,6781,131071,216991}=true := by decide +kernel

theorem hc1686 : searchClosed 16 17 {47,53,71,127,283,3391,6781,131071}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,6781,131071}) [{47,53,71,127,283,3391,6781,131071},{47,53,71,127,283,3391,6781,131071,216991}] (by decide +kernel) ⟨hc1684,hc1685,True.intro⟩

theorem hc1687 : searchClosed 15 18 {47,53,71,127,283,3391,6781,71881,131071}=true := by decide +kernel

theorem hc1688 : searchClosed 15 18 {47,53,71,127,283,3391,6781,71881,131071,216991}=true := by decide +kernel

theorem hc1689 : searchClosed 16 17 {47,53,71,127,283,3391,6781,71881,131071}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,6781,71881,131071}) [{47,53,71,127,283,3391,6781,71881,131071},{47,53,71,127,283,3391,6781,71881,131071,216991}] (by decide +kernel) ⟨hc1687,hc1688,True.intro⟩

theorem hc1690 : searchClosed 17 16 {47,53,71,127,283,3391,6781}=true := close_split (k:=16) (L:=16) (P:={47,53,71,127,283,3391,6781}) [{47,53,71,127,283,3391,6781},{47,53,71,127,283,3391,6781,71881},{47,53,71,127,283,3391,6781,131071},{47,53,71,127,283,3391,6781,71881,131071}] (by decide +kernel) ⟨hc1680,hc1683,hc1686,hc1689,True.intro⟩

theorem hc1691 : searchClosed 18 15 {47,53,71,127,283,3391,6781}=true := close_split (k:=17) (L:=15) (P:={47,53,71,127,283,3391,6781}) [{47,53,71,127,283,3391,6781}] (by decide +kernel) ⟨hc1690,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
