import SeedBudget.SevenTableParts.Part0092

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1608 : searchClosed 50 11 {53,71,127,211,283,421,1697}=true := by decide +kernel

theorem hc1609 : searchClosed 50 11 {53,71,127,211,283,421,1523,1697}=true := by decide +kernel

theorem hc1610 : searchClosed 51 10 {53,71,127,211,283,421}=true := close_split (k:=50) (L:=10) (P:={53,71,127,211,283,421}) [{53,71,127,211,283,421},{53,71,127,211,283,421,1151},{53,71,127,211,283,421,1523},{53,71,127,211,283,421,1697},{53,71,127,211,283,421,1523,1697}] (by decide +kernel) ⟨hc1605,hc1606,hc1607,hc1608,hc1609,True.intro⟩

theorem hc1611 : searchClosed 51 10 {53,71,127,211,283,421,761}=true := by decide +kernel

theorem hc1612 : searchClosed 52 9 {53,71,127,211,283,421}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211,283,421}) [{53,71,127,211,283,421},{53,71,127,211,283,421,761}] (by decide +kernel) ⟨hc1610,hc1611,True.intro⟩

theorem hc1613 : searchClosed 51 10 {53,71,127,211,383,421}=true := by decide +kernel

theorem hc1614 : searchClosed 51 10 {53,71,127,211,383,421,761}=true := by decide +kernel

theorem hc1615 : searchClosed 52 9 {53,71,127,211,383,421}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211,383,421}) [{53,71,127,211,383,421},{53,71,127,211,383,421,761}] (by decide +kernel) ⟨hc1613,hc1614,True.intro⟩

theorem hc1616 : searchClosed 50 11 {53,71,127,211,283,383,421}=true := by decide +kernel

theorem hc1617 : searchClosed 50 11 {53,71,127,211,283,383,421,1523}=true := by decide +kernel

theorem hc1618 : searchClosed 50 11 {53,71,127,211,283,383,421,1531}=true := by decide +kernel

theorem hc1619 : searchClosed 50 11 {53,71,127,211,283,383,421,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
