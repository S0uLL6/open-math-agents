import SeedBudget.HalfTableParts.Part094

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1710 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127,71881,262111}=true := by decide +kernel

theorem hc1711 : searchClosed 16 17 {47,53,71,127,283,3391,8191,27127,71881}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,27127,71881}) [{47,53,71,127,283,3391,8191,27127,71881},{47,53,71,127,283,3391,8191,27127,71881,262111}] (by decide +kernel) ⟨hc1709,hc1710,True.intro⟩

theorem hc1712 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127,131071}=true := by decide +kernel

theorem hc1713 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127,131071,262111}=true := by decide +kernel

theorem hc1714 : searchClosed 16 17 {47,53,71,127,283,3391,8191,27127,131071}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,27127,131071}) [{47,53,71,127,283,3391,8191,27127,131071},{47,53,71,127,283,3391,8191,27127,131071,262111}] (by decide +kernel) ⟨hc1712,hc1713,True.intro⟩

theorem hc1715 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127,71881,131071}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
