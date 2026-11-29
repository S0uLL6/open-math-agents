import SeedBudget.SevenTableParts.Part0089

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1560 : searchClosed 52 9 {53,71,127,283}=true := close_split (k:=51) (L:=9) (P:={53,71,127,283}) [{53,71,127,283},{53,71,127,283,761},{53,71,127,283,953}] (by decide +kernel) ⟨hc1557,hc1558,hc1559,True.intro⟩

theorem hc1561 : searchClosed 52 9 {53,71,127,317}=true := by decide +kernel

theorem hc1562 : searchClosed 51 10 {53,71,127,383}=true := by decide +kernel

theorem hc1563 : searchClosed 51 10 {53,71,127,383,761}=true := by decide +kernel

theorem hc1564 : searchClosed 52 9 {53,71,127,383}=true := close_split (k:=51) (L:=9) (P:={53,71,127,383}) [{53,71,127,383},{53,71,127,383,761}] (by decide +kernel) ⟨hc1562,hc1563,True.intro⟩

theorem hc1565 : searchClosed 51 10 {53,71,127,283,317}=true := by decide +kernel

theorem hc1566 : searchClosed 51 10 {53,71,127,283,317,761}=true := by decide +kernel

theorem hc1567 : searchClosed 52 9 {53,71,127,283,317}=true := close_split (k:=51) (L:=9) (P:={53,71,127,283,317}) [{53,71,127,283,317},{53,71,127,283,317,761}] (by decide +kernel) ⟨hc1565,hc1566,True.intro⟩

theorem hc1568 : searchClosed 51 10 {53,71,127,283,383}=true := by decide +kernel

theorem hc1569 : searchClosed 51 10 {53,71,127,283,383,761}=true := by decide +kernel

theorem hc1570 : searchClosed 52 9 {53,71,127,283,383}=true := close_split (k:=51) (L:=9) (P:={53,71,127,283,383}) [{53,71,127,283,383},{53,71,127,283,383,761}] (by decide +kernel) ⟨hc1568,hc1569,True.intro⟩

theorem hc1571 : searchClosed 52 9 {53,71,127,317,383}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
