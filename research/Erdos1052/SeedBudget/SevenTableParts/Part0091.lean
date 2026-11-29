import SeedBudget.SevenTableParts.Part0090

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1572 : searchClosed 52 9 {53,71,127,283,317,383}=true := by decide +kernel

theorem hc1573 : searchClosed 53 8 {53,71,127}=true := close_split (k:=52) (L:=8) (P:={53,71,127}) [{53,71,127},{53,71,127,283},{53,71,127,317},{53,71,127,383},{53,71,127,283,317},{53,71,127,283,383},{53,71,127,317,383},{53,71,127,283,317,383}] (by decide +kernel) ⟨hc1556,hc1560,hc1561,hc1564,hc1567,hc1570,hc1571,hc1572,True.intro⟩

theorem hc1574 : searchClosed 52 9 {53,71,127,191}=true := by decide +kernel

theorem hc1575 : searchClosed 52 9 {53,71,127,191,283}=true := by decide +kernel

theorem hc1576 : searchClosed 52 9 {53,71,127,191,317}=true := by decide +kernel

theorem hc1577 : searchClosed 52 9 {53,71,127,191,383}=true := by decide +kernel

theorem hc1578 : searchClosed 52 9 {53,71,127,191,283,317}=true := by decide +kernel

theorem hc1579 : searchClosed 50 11 {53,71,127,191,283,383}=true := by decide +kernel

theorem hc1580 : searchClosed 50 11 {53,71,127,191,283,383,1531}=true := by decide +kernel

theorem hc1581 : searchClosed 51 10 {53,71,127,191,283,383}=true := close_split (k:=50) (L:=10) (P:={53,71,127,191,283,383}) [{53,71,127,191,283,383},{53,71,127,191,283,383,1531}] (by decide +kernel) ⟨hc1579,hc1580,True.intro⟩

theorem hc1582 : searchClosed 52 9 {53,71,127,191,283,383}=true := close_split (k:=51) (L:=9) (P:={53,71,127,191,283,383}) [{53,71,127,191,283,383}] (by decide +kernel) ⟨hc1581,True.intro⟩

theorem hc1583 : searchClosed 53 8 {53,71,127,191}=true := close_split (k:=52) (L:=8) (P:={53,71,127,191}) [{53,71,127,191},{53,71,127,191,283},{53,71,127,191,317},{53,71,127,191,383},{53,71,127,191,283,317},{53,71,127,191,283,383}] (by decide +kernel) ⟨hc1574,hc1575,hc1576,hc1577,hc1578,hc1582,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
