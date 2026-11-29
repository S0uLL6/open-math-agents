import SeedBudget.HalfTableParts.Part087

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1608 : searchClosed 22 11 {47,53,127,191,211,383,421,751,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,383,421,751,1531}) [{47,53,127,191,211,383,421,751,1531},{47,53,127,191,211,383,421,751,1531,3061}] (by decide +kernel) ⟨hc1481,hc1607,True.intro⟩

theorem hc1609 : searchClosed 23 10 {47,53,127,191,211,383,421,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,383,421,751}) [{47,53,127,191,211,383,421,751},{47,53,127,191,211,383,421,751,1531}] (by decide +kernel) ⟨hc1471,hc1608,True.intro⟩

theorem hc1610 : searchClosed 24 9 {47,53,127,191,211,383,421}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,211,383,421}) [{47,53,127,191,211,383,421},{47,53,127,191,211,383,421,751}] (by decide +kernel) ⟨hc1465,hc1609,True.intro⟩

theorem hc1611 : searchClosed 25 8 {47,53,127,191,211}=true := close_split (k:=24) (L:=8) (P:={47,53,127,191,211}) [{47,53,127,191,211},{47,53,127,191,211,281},{47,53,127,191,211,383},{47,53,127,191,211,421},{47,53,127,191,211,281,421},{47,53,127,191,211,383,421}] (by decide +kernel) ⟨hc1361,hc1366,hc1389,hc1443,hc1451,hc1610,True.intro⟩

theorem hc1612 : searchClosed 26 7 {47,53,127}=true := close_split (k:=25) (L:=7) (P:={47,53,127}) [{47,53,127},{47,53,127,191},{47,53,127,211},{47,53,127,191,211}] (by decide +kernel) ⟨hc1027,hc1062,hc1324,hc1611,True.intro⟩

theorem hc1613 : searchClosed 20 13 {47,53,71,127}=true := by decide +kernel

theorem hc1614 : searchClosed 20 13 {47,53,71,127,6673}=true := by decide +kernel

theorem hc1615 : searchClosed 20 13 {47,53,71,127,8191}=true := by decide +kernel

theorem hc1616 : searchClosed 20 13 {47,53,71,127,6673,8191}=true := by decide +kernel

theorem hc1617 : searchClosed 21 12 {47,53,71,127}=true := close_split (k:=20) (L:=12) (P:={47,53,71,127}) [{47,53,71,127},{47,53,71,127,6673},{47,53,71,127,8191},{47,53,71,127,6673,8191}] (by decide +kernel) ⟨hc1613,hc1614,hc1615,hc1616,True.intro⟩

theorem hc1618 : searchClosed 20 13 {47,53,71,127,3391}=true := by decide +kernel

theorem hc1619 : searchClosed 20 13 {47,53,71,127,3391,6673}=true := by decide +kernel

theorem hc1620 : searchClosed 20 13 {47,53,71,127,3391,6781}=true := by decide +kernel

theorem hc1621 : searchClosed 20 13 {47,53,71,127,3391,8191}=true := by decide +kernel

theorem hc1622 : searchClosed 20 13 {47,53,71,127,3391,6673,6781}=true := by decide +kernel

theorem hc1623 : searchClosed 20 13 {47,53,71,127,3391,6673,8191}=true := by decide +kernel

theorem hc1624 : searchClosed 20 13 {47,53,71,127,3391,6781,8191}=true := by decide +kernel

theorem hc1625 : searchClosed 20 13 {47,53,71,127,3391,6673,6781,8191}=true := by decide +kernel

theorem hc1626 : searchClosed 21 12 {47,53,71,127,3391}=true := close_split (k:=20) (L:=12) (P:={47,53,71,127,3391}) [{47,53,71,127,3391},{47,53,71,127,3391,6673},{47,53,71,127,3391,6781},{47,53,71,127,3391,8191},{47,53,71,127,3391,6673,6781},{47,53,71,127,3391,6673,8191},{47,53,71,127,3391,6781,8191},{47,53,71,127,3391,6673,6781,8191}] (by decide +kernel) ⟨hc1618,hc1619,hc1620,hc1621,hc1622,hc1623,hc1624,hc1625,True.intro⟩

theorem hc1627 : searchClosed 22 11 {47,53,71,127}=true := close_split (k:=21) (L:=11) (P:={47,53,71,127}) [{47,53,71,127},{47,53,71,127,3391}] (by decide +kernel) ⟨hc1617,hc1626,True.intro⟩

theorem hc1628 : searchClosed 23 10 {47,53,71,127}=true := close_split (k:=22) (L:=10) (P:={47,53,71,127}) [{47,53,71,127}] (by decide +kernel) ⟨hc1627,True.intro⟩

theorem hc1629 : searchClosed 20 13 {47,53,71,127,751}=true := by decide +kernel

theorem hc1630 : searchClosed 20 13 {47,53,71,127,751,6007}=true := by decide +kernel

theorem hc1631 : searchClosed 20 13 {47,53,71,127,751,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
