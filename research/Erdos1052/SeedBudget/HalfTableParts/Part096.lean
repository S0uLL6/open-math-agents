import SeedBudget.HalfTableParts.Part095

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1716 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127,71881,131071,262111}=true := by decide +kernel

theorem hc1717 : searchClosed 16 17 {47,53,71,127,283,3391,8191,27127,71881,131071}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,27127,71881,131071}) [{47,53,71,127,283,3391,8191,27127,71881,131071},{47,53,71,127,283,3391,8191,27127,71881,131071,262111}] (by decide +kernel) ⟨hc1715,hc1716,True.intro⟩

theorem hc1718 : searchClosed 17 16 {47,53,71,127,283,3391,8191,27127}=true := close_split (k:=16) (L:=16) (P:={47,53,71,127,283,3391,8191,27127}) [{47,53,71,127,283,3391,8191,27127},{47,53,71,127,283,3391,8191,27127,71881},{47,53,71,127,283,3391,8191,27127,131071},{47,53,71,127,283,3391,8191,27127,71881,131071}] (by decide +kernel) ⟨hc1708,hc1711,hc1714,hc1717,True.intro⟩

theorem hc1719 : searchClosed 18 15 {47,53,71,127,283,3391,8191,27127}=true := close_split (k:=17) (L:=15) (P:={47,53,71,127,283,3391,8191,27127}) [{47,53,71,127,283,3391,8191,27127}] (by decide +kernel) ⟨hc1718,True.intro⟩

theorem hc1720 : searchClosed 19 14 {47,53,71,127,283,3391,8191}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,3391,8191}) [{47,53,71,127,283,3391,8191},{47,53,71,127,283,3391,8191,27127}] (by decide +kernel) ⟨hc1705,hc1719,True.intro⟩

theorem hc1721 : searchClosed 16 17 {47,53,71,127,283,3391,8191,16381}=true := by decide +kernel

theorem hc1722 : searchClosed 15 18 {47,53,71,127,283,3391,8191,16381,71881}=true := by decide +kernel

theorem hc1723 : searchClosed 16 17 {47,53,71,127,283,3391,8191,16381,71881}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,16381,71881}) [{47,53,71,127,283,3391,8191,16381,71881}] (by decide +kernel) ⟨hc1722,True.intro⟩

theorem hc1724 : searchClosed 16 17 {47,53,71,127,283,3391,8191,16381,131071}=true := by decide +kernel

theorem hc1725 : searchClosed 14 19 {47,53,71,127,283,3391,8191,16381,71881,131071}=true := by decide +kernel

theorem hc1726 : searchClosed 14 19 {47,53,71,127,283,3391,8191,16381,71881,131071,524287}=true := by decide +kernel

theorem hc1727 : searchClosed 15 18 {47,53,71,127,283,3391,8191,16381,71881,131071}=true := close_split (k:=14) (L:=18) (P:={47,53,71,127,283,3391,8191,16381,71881,131071}) [{47,53,71,127,283,3391,8191,16381,71881,131071},{47,53,71,127,283,3391,8191,16381,71881,131071,524287}] (by decide +kernel) ⟨hc1725,hc1726,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
