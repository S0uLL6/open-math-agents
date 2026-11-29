import SeedBudget.HalfTableParts.Part089

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1644 : searchClosed 23 10 {47,53,71,127,751}=true := close_split (k:=22) (L:=10) (P:={47,53,71,127,751}) [{47,53,71,127,751}] (by decide +kernel) ⟨hc1643,True.intro⟩

theorem hc1645 : searchClosed 24 9 {47,53,71,127}=true := close_split (k:=23) (L:=9) (P:={47,53,71,127}) [{47,53,71,127},{47,53,71,127,751}] (by decide +kernel) ⟨hc1628,hc1644,True.intro⟩

theorem hc1646 : searchClosed 18 15 {47,53,71,127,283}=true := by decide +kernel

theorem hc1647 : searchClosed 18 15 {47,53,71,127,283,19927}=true := by decide +kernel

theorem hc1648 : searchClosed 19 14 {47,53,71,127,283}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283}) [{47,53,71,127,283},{47,53,71,127,283,19927}] (by decide +kernel) ⟨hc1646,hc1647,True.intro⟩

theorem hc1649 : searchClosed 18 15 {47,53,71,127,283,13567}=true := by decide +kernel

theorem hc1650 : searchClosed 19 14 {47,53,71,127,283,13567}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,13567}) [{47,53,71,127,283,13567}] (by decide +kernel) ⟨hc1649,True.intro⟩

theorem hc1651 : searchClosed 20 13 {47,53,71,127,283}=true := close_split (k:=19) (L:=13) (P:={47,53,71,127,283}) [{47,53,71,127,283},{47,53,71,127,283,13567}] (by decide +kernel) ⟨hc1648,hc1650,True.intro⟩

theorem hc1652 : searchClosed 18 15 {47,53,71,127,283,8191}=true := by decide +kernel

theorem hc1653 : searchClosed 18 15 {47,53,71,127,283,8191,19927}=true := by decide +kernel

theorem hc1654 : searchClosed 19 14 {47,53,71,127,283,8191}=true := close_split (k:=18) (L:=14) (P:={47,53,71,127,283,8191}) [{47,53,71,127,283,8191},{47,53,71,127,283,8191,19927}] (by decide +kernel) ⟨hc1652,hc1653,True.intro⟩

theorem hc1655 : searchClosed 18 15 {47,53,71,127,283,8191,13567}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
