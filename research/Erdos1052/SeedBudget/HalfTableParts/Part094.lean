import SeedBudget.HalfTableParts.Part093

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1704 : searchClosed 17 16 {47,53,71,127,283,3391,8191}=true := close_split (k:=16) (L:=16) (P:={47,53,71,127,283,3391,8191}) [{47,53,71,127,283,3391,8191},{47,53,71,127,283,3391,8191,71881},{47,53,71,127,283,3391,8191,131071},{47,53,71,127,283,3391,8191,71881,131071}] (by decide +kernel) ⟨hc1694,hc1697,hc1700,hc1703,True.intro⟩

theorem hc1705 : searchClosed 18 15 {47,53,71,127,283,3391,8191}=true := close_split (k:=17) (L:=15) (P:={47,53,71,127,283,3391,8191}) [{47,53,71,127,283,3391,8191}] (by decide +kernel) ⟨hc1704,True.intro⟩

theorem hc1706 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127}=true := by decide +kernel

theorem hc1707 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127,262111}=true := by decide +kernel

theorem hc1708 : searchClosed 16 17 {47,53,71,127,283,3391,8191,27127}=true := close_split (k:=15) (L:=17) (P:={47,53,71,127,283,3391,8191,27127}) [{47,53,71,127,283,3391,8191,27127},{47,53,71,127,283,3391,8191,27127,262111}] (by decide +kernel) ⟨hc1706,hc1707,True.intro⟩

theorem hc1709 : searchClosed 15 18 {47,53,71,127,283,3391,8191,27127,71881}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
