import SeedBudget.SevenTableParts.Part0095

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1644 : searchClosed 49 12 {53,71,127,191,211,283,383,421,1531,3061}=true := by decide +kernel

theorem hc1645 : searchClosed 50 11 {53,71,127,191,211,283,383,421,1531}=true := close_split (k:=49) (L:=11) (P:={53,71,127,191,211,283,383,421,1531}) [{53,71,127,191,211,283,383,421,1531},{53,71,127,191,211,283,383,421,1531,3061}] (by decide +kernel) ⟨hc1643,hc1644,True.intro⟩

theorem hc1646 : searchClosed 51 10 {53,71,127,191,211,283,383,421}=true := close_split (k:=50) (L:=10) (P:={53,71,127,191,211,283,383,421}) [{53,71,127,191,211,283,383,421},{53,71,127,191,211,283,383,421,1531}] (by decide +kernel) ⟨hc1642,hc1645,True.intro⟩

theorem hc1647 : searchClosed 52 9 {53,71,127,191,211,283,383,421}=true := close_split (k:=51) (L:=9) (P:={53,71,127,191,211,283,383,421}) [{53,71,127,191,211,283,383,421}] (by decide +kernel) ⟨hc1646,True.intro⟩

theorem hc1648 : searchClosed 53 8 {53,71,127,191,211}=true := close_split (k:=52) (L:=8) (P:={53,71,127,191,211}) [{53,71,127,191,211},{53,71,127,191,211,283},{53,71,127,191,211,383},{53,71,127,191,211,421},{53,71,127,191,211,283,383},{53,71,127,191,211,283,421},{53,71,127,191,211,383,421},{53,71,127,191,211,283,383,421}] (by decide +kernel) ⟨hc1626,hc1632,hc1633,hc1636,hc1637,hc1640,hc1641,hc1647,True.intro⟩

theorem hc1649 : searchClosed 54 7 {53,71,127}=true := close_split (k:=53) (L:=7) (P:={53,71,127}) [{53,71,127},{53,71,127,191},{53,71,127,211},{53,71,127,191,211}] (by decide +kernel) ⟨hc1573,hc1583,hc1625,hc1648,True.intro⟩

theorem hc1650 : searchClosed 52 9 {53,107,127}=true := by decide +kernel

theorem hc1651 : searchClosed 52 9 {53,107,127,317}=true := by decide +kernel

theorem hc1652 : searchClosed 52 9 {53,107,127,383}=true := by decide +kernel

theorem hc1653 : searchClosed 53 8 {53,107,127}=true := close_split (k:=52) (L:=8) (P:={53,107,127}) [{53,107,127},{53,107,127,317},{53,107,127,383}] (by decide +kernel) ⟨hc1650,hc1651,hc1652,True.intro⟩

theorem hc1654 : searchClosed 53 8 {53,107,127,191}=true := by decide +kernel

theorem hc1655 : searchClosed 51 10 {53,107,127,211}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
