import SeedBudget.HalfTableParts.Part088

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1632 : searchClosed 20 13 {47,53,71,127,751,6007,8191}=true := by decide +kernel

theorem hc1633 : searchClosed 21 12 {47,53,71,127,751}=true := close_split (k:=20) (L:=12) (P:={47,53,71,127,751}) [{47,53,71,127,751},{47,53,71,127,751,6007},{47,53,71,127,751,8191},{47,53,71,127,751,6007,8191}] (by decide +kernel) ⟨hc1629,hc1630,hc1631,hc1632,True.intro⟩

theorem hc1634 : searchClosed 20 13 {47,53,71,127,751,3391}=true := by decide +kernel

theorem hc1635 : searchClosed 20 13 {47,53,71,127,751,3391,6007}=true := by decide +kernel

theorem hc1636 : searchClosed 20 13 {47,53,71,127,751,3391,6781}=true := by decide +kernel

theorem hc1637 : searchClosed 20 13 {47,53,71,127,751,3391,8191}=true := by decide +kernel

theorem hc1638 : searchClosed 20 13 {47,53,71,127,751,3391,6007,6781}=true := by decide +kernel

theorem hc1639 : searchClosed 20 13 {47,53,71,127,751,3391,6007,8191}=true := by decide +kernel

theorem hc1640 : searchClosed 20 13 {47,53,71,127,751,3391,6781,8191}=true := by decide +kernel

theorem hc1641 : searchClosed 20 13 {47,53,71,127,751,3391,6007,6781,8191}=true := by decide +kernel

theorem hc1642 : searchClosed 21 12 {47,53,71,127,751,3391}=true := close_split (k:=20) (L:=12) (P:={47,53,71,127,751,3391}) [{47,53,71,127,751,3391},{47,53,71,127,751,3391,6007},{47,53,71,127,751,3391,6781},{47,53,71,127,751,3391,8191},{47,53,71,127,751,3391,6007,6781},{47,53,71,127,751,3391,6007,8191},{47,53,71,127,751,3391,6781,8191},{47,53,71,127,751,3391,6007,6781,8191}] (by decide +kernel) ⟨hc1634,hc1635,hc1636,hc1637,hc1638,hc1639,hc1640,hc1641,True.intro⟩

theorem hc1643 : searchClosed 22 11 {47,53,71,127,751}=true := close_split (k:=21) (L:=11) (P:={47,53,71,127,751}) [{47,53,71,127,751},{47,53,71,127,751,3391}] (by decide +kernel) ⟨hc1633,hc1642,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
