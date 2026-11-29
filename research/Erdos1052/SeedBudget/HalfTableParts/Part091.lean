import SeedBudget.HalfTableParts.Part090

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1656 : searchClosed 19 14 {47,53,71,127,283,8191,13567}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,8191,13567}) [{47,53,71,127,283,8191,13567}] (by decide +kernel) ⟨hc1655,True.intro⟩

theorem hc1657 : searchClosed 18 15 {47,53,71,127,283,8191,16381}=true := by decide +kernel

theorem hc1658 : searchClosed 18 15 {47,53,71,127,283,8191,16381,19927}=true := by decide +kernel

theorem hc1659 : searchClosed 19 14 {47,53,71,127,283,8191,16381}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,8191,16381}) [{47,53,71,127,283,8191,16381},{47,53,71,127,283,8191,16381,19927}] (by decide +kernel) ⟨hc1657,hc1658,True.intro⟩

theorem hc1660 : searchClosed 18 15 {47,53,71,127,283,8191,13567,16381}=true := by decide +kernel

theorem hc1661 : searchClosed 19 14 {47,53,71,127,283,8191,13567,16381}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,8191,13567,16381}) [{47,53,71,127,283,8191,13567,16381}] (by decide +kernel) ⟨hc1660,True.intro⟩

theorem hc1662 : searchClosed 20 13 {47,53,71,127,283,8191}=true := close_split (k:=19) (L:=13) (P:={47,53,71,127,283,8191}) [{47,53,71,127,283,8191},{47,53,71,127,283,8191,13567},{47,53,71,127,283,8191,16381},{47,53,71,127,283,8191,13567,16381}] (by decide +kernel) ⟨hc1654,hc1656,hc1659,hc1661,True.intro⟩

theorem hc1663 : searchClosed 21 12 {47,53,71,127,283}=true := close_split (k:=20) (L:=12) (P:={47,53,71,127,283}) [{47,53,71,127,283},{47,53,71,127,283,8191}] (by decide +kernel) ⟨hc1651,hc1662,True.intro⟩

theorem hc1664 : searchClosed 16 17 {47,53,71,127,283,3391}=true := by decide +kernel

theorem hc1665 : searchClosed 16 17 {47,53,71,127,283,3391,71881}=true := by decide +kernel

theorem hc1666 : searchClosed 16 17 {47,53,71,127,283,3391,131071}=true := by decide +kernel

theorem hc1667 : searchClosed 16 17 {47,53,71,127,283,3391,71881,131071}=true := by decide +kernel

theorem hc1668 : searchClosed 17 16 {47,53,71,127,283,3391}=true := close_split (k:=16) (L:=16) (P:={47,53,71,127,283,3391}) [{47,53,71,127,283,3391},{47,53,71,127,283,3391,71881},{47,53,71,127,283,3391,131071},{47,53,71,127,283,3391,71881,131071}] (by decide +kernel) ⟨hc1664,hc1665,hc1666,hc1667,True.intro⟩

theorem hc1669 : searchClosed 18 15 {47,53,71,127,283,3391}=true := close_split (k:=17) (L:=15) (P:={47,53,71,127,283,3391}) [{47,53,71,127,283,3391}] (by decide +kernel) ⟨hc1668,True.intro⟩

theorem hc1670 : searchClosed 16 17 {47,53,71,127,283,3391,27127}=true := by decide +kernel

theorem hc1671 : searchClosed 16 17 {47,53,71,127,283,3391,27127,71881}=true := by decide +kernel

theorem hc1672 : searchClosed 16 17 {47,53,71,127,283,3391,27127,131071}=true := by decide +kernel

theorem hc1673 : searchClosed 16 17 {47,53,71,127,283,3391,27127,71881,131071}=true := by decide +kernel

theorem hc1674 : searchClosed 17 16 {47,53,71,127,283,3391,27127}=true := close_split (k:=16) (L:=16) (P:={47,53,71,127,283,3391,27127}) [{47,53,71,127,283,3391,27127},{47,53,71,127,283,3391,27127,71881},{47,53,71,127,283,3391,27127,131071},{47,53,71,127,283,3391,27127,71881,131071}] (by decide +kernel) ⟨hc1670,hc1671,hc1672,hc1673,True.intro⟩

theorem hc1675 : searchClosed 18 15 {47,53,71,127,283,3391,27127}=true := close_split (k:=17) (L:=15) (P:={47,53,71,127,283,3391,27127}) [{47,53,71,127,283,3391,27127}] (by decide +kernel) ⟨hc1674,True.intro⟩

theorem hc1676 : searchClosed 19 14 {47,53,71,127,283,3391}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,3391}) [{47,53,71,127,283,3391},{47,53,71,127,283,3391,27127}] (by decide +kernel) ⟨hc1669,hc1675,True.intro⟩

theorem hc1677 : searchClosed 20 13 {47,53,71,127,283,3391}=true := close_split (k:=19) (L:=13) (P:={47,53,71,127,283,3391}) [{47,53,71,127,283,3391}] (by decide +kernel) ⟨hc1676,True.intro⟩

theorem hc1678 : searchClosed 15 18 {47,53,71,127,283,3391,6781}=true := by decide +kernel

theorem hc1679 : searchClosed 15 18 {47,53,71,127,283,3391,6781,216991}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
