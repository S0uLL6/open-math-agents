import SeedBudget.HalfTableParts.Part096

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1728 : searchClosed 16 17 {47,53,71,127,283,3391,8191,16381,71881,131071}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,16381,71881,131071}) [{47,53,71,127,283,3391,8191,16381,71881,131071}] (by decide +kernel) ⟨hc1727,True.intro⟩

theorem hc1729 : searchClosed 17 16 {47,53,71,127,283,3391,8191,16381}=true := close_split (k:=16) (L:=16) (P:={47,53,71,127,283,3391,8191,16381}) [{47,53,71,127,283,3391,8191,16381},{47,53,71,127,283,3391,8191,16381,71881},{47,53,71,127,283,3391,8191,16381,131071},{47,53,71,127,283,3391,8191,16381,71881,131071}] (by decide +kernel) ⟨hc1721,hc1723,hc1724,hc1728,True.intro⟩

theorem hc1730 : searchClosed 18 15 {47,53,71,127,283,3391,8191,16381}=true := close_split (k:=17) (L:=15) (P:={47,53,71,127,283,3391,8191,16381}) [{47,53,71,127,283,3391,8191,16381}] (by decide +kernel) ⟨hc1729,True.intro⟩

theorem hc1731 : searchClosed 14 19 {47,53,71,127,283,3391,8191,16381,27127}=true := by decide +kernel

theorem hc1732 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287}=true := by decide +kernel

theorem hc1733 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287,579583}=true := by decide +kernel

theorem hc1734 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287,770047}=true := by decide +kernel

theorem hc1735 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287,1048573}=true := by decide +kernel

theorem hc1736 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287,579583,770047}=true := by decide +kernel

theorem hc1737 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287,579583,1048573}=true := by decide +kernel

theorem hc1738 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287,770047,1048573}=true := by decide +kernel

theorem hc1739 : searchClosed 13 20 {47,53,71,127,283,3391,8191,16381,27127,524287,579583,770047,1048573}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
