import SeedBudget.SevenTableParts.Part0093

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1620 : searchClosed 50 11 {53,71,127,211,283,383,421,1523,1531}=true := by decide +kernel

theorem hc1621 : searchClosed 50 11 {53,71,127,211,283,383,421,1531,1697}=true := by decide +kernel

theorem hc1622 : searchClosed 51 10 {53,71,127,211,283,383,421}=true := close_split (k:=50) (L:=10) (P:={53,71,127,211,283,383,421}) [{53,71,127,211,283,383,421},{53,71,127,211,283,383,421,1523},{53,71,127,211,283,383,421,1531},{53,71,127,211,283,383,421,1697},{53,71,127,211,283,383,421,1523,1531},{53,71,127,211,283,383,421,1531,1697}] (by decide +kernel) ⟨hc1616,hc1617,hc1618,hc1619,hc1620,hc1621,True.intro⟩

theorem hc1623 : searchClosed 51 10 {53,71,127,211,283,383,421,761}=true := by decide +kernel

theorem hc1624 : searchClosed 52 9 {53,71,127,211,283,383,421}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211,283,383,421}) [{53,71,127,211,283,383,421},{53,71,127,211,283,383,421,761}] (by decide +kernel) ⟨hc1622,hc1623,True.intro⟩

theorem hc1625 : searchClosed 53 8 {53,71,127,211}=true := close_split (k:=52) (L:=8) (P:={53,71,127,211}) [{53,71,127,211},{53,71,127,211,283},{53,71,127,211,383},{53,71,127,211,421},{53,71,127,211,283,383},{53,71,127,211,283,421},{53,71,127,211,383,421},{53,71,127,211,283,383,421}] (by decide +kernel) ⟨hc1586,hc1589,hc1592,hc1595,hc1604,hc1612,hc1615,hc1624,True.intro⟩

theorem hc1626 : searchClosed 52 9 {53,71,127,191,211}=true := by decide +kernel

theorem hc1627 : searchClosed 50 11 {53,71,127,191,211,283}=true := by decide +kernel

theorem hc1628 : searchClosed 50 11 {53,71,127,191,211,283,1523}=true := by decide +kernel

theorem hc1629 : searchClosed 50 11 {53,71,127,191,211,283,1697}=true := by decide +kernel

theorem hc1630 : searchClosed 51 10 {53,71,127,191,211,283}=true := close_split (k:=50) (L:=10) (P:={53,71,127,191,211,283}) [{53,71,127,191,211,283},{53,71,127,191,211,283,1523},{53,71,127,191,211,283,1697}] (by decide +kernel) ⟨hc1627,hc1628,hc1629,True.intro⟩

theorem hc1631 : searchClosed 51 10 {53,71,127,191,211,283,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
