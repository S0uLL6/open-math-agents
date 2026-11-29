import SeedBudget.SevenTableParts.Part0091

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1584 : searchClosed 51 10 {53,71,127,211}=true := by decide +kernel

theorem hc1585 : searchClosed 51 10 {53,71,127,211,761}=true := by decide +kernel

theorem hc1586 : searchClosed 52 9 {53,71,127,211}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211}) [{53,71,127,211},{53,71,127,211,761}] (by decide +kernel) ⟨hc1584,hc1585,True.intro⟩

theorem hc1587 : searchClosed 51 10 {53,71,127,211,283}=true := by decide +kernel

theorem hc1588 : searchClosed 51 10 {53,71,127,211,283,761}=true := by decide +kernel

theorem hc1589 : searchClosed 52 9 {53,71,127,211,283}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211,283}) [{53,71,127,211,283},{53,71,127,211,283,761}] (by decide +kernel) ⟨hc1587,hc1588,True.intro⟩

theorem hc1590 : searchClosed 51 10 {53,71,127,211,383}=true := by decide +kernel

theorem hc1591 : searchClosed 51 10 {53,71,127,211,383,761}=true := by decide +kernel

theorem hc1592 : searchClosed 52 9 {53,71,127,211,383}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211,383}) [{53,71,127,211,383},{53,71,127,211,383,761}] (by decide +kernel) ⟨hc1590,hc1591,True.intro⟩

theorem hc1593 : searchClosed 51 10 {53,71,127,211,421}=true := by decide +kernel

theorem hc1594 : searchClosed 51 10 {53,71,127,211,421,761}=true := by decide +kernel

theorem hc1595 : searchClosed 52 9 {53,71,127,211,421}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211,421}) [{53,71,127,211,421},{53,71,127,211,421,761}] (by decide +kernel) ⟨hc1593,hc1594,True.intro⟩

theorem hc1596 : searchClosed 50 11 {53,71,127,211,283,383}=true := by decide +kernel

theorem hc1597 : searchClosed 50 11 {53,71,127,211,283,383,1523}=true := by decide +kernel

theorem hc1598 : searchClosed 50 11 {53,71,127,211,283,383,1531}=true := by decide +kernel

theorem hc1599 : searchClosed 50 11 {53,71,127,211,283,383,1697}=true := by decide +kernel

theorem hc1600 : searchClosed 50 11 {53,71,127,211,283,383,1523,1531}=true := by decide +kernel

theorem hc1601 : searchClosed 50 11 {53,71,127,211,283,383,1531,1697}=true := by decide +kernel

theorem hc1602 : searchClosed 51 10 {53,71,127,211,283,383}=true := close_split (k:=50) (L:=10) (P:={53,71,127,211,283,383}) [{53,71,127,211,283,383},{53,71,127,211,283,383,1523},{53,71,127,211,283,383,1531},{53,71,127,211,283,383,1697},{53,71,127,211,283,383,1523,1531},{53,71,127,211,283,383,1531,1697}] (by decide +kernel) ⟨hc1596,hc1597,hc1598,hc1599,hc1600,hc1601,True.intro⟩

theorem hc1603 : searchClosed 51 10 {53,71,127,211,283,383,761}=true := by decide +kernel

theorem hc1604 : searchClosed 52 9 {53,71,127,211,283,383}=true := close_split (k:=51) (L:=9) (P:={53,71,127,211,283,383}) [{53,71,127,211,283,383},{53,71,127,211,283,383,761}] (by decide +kernel) ⟨hc1602,hc1603,True.intro⟩

theorem hc1605 : searchClosed 50 11 {53,71,127,211,283,421}=true := by decide +kernel

theorem hc1606 : searchClosed 50 11 {53,71,127,211,283,421,1151}=true := by decide +kernel

theorem hc1607 : searchClosed 50 11 {53,71,127,211,283,421,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
