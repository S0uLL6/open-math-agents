import SeedBudget.SevenTableParts.Part0088

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1548 : searchClosed 51 10 {53,127,191,211,383,421,761}=true := by decide +kernel

theorem hc1549 : searchClosed 52 9 {53,127,191,211,383,421}=true := close_split (k:=51) (L:=9) (P:={53,127,191,211,383,421}) [{53,127,191,211,383,421},{53,127,191,211,383,421,761}] (by decide +kernel) ⟨hc1547,hc1548,True.intro⟩

theorem hc1550 : searchClosed 52 9 {53,127,191,211,421,431}=true := by decide +kernel

theorem hc1551 : searchClosed 53 8 {53,127,191,211}=true := close_split (k:=52) (L:=8) (P:={53,127,191,211}) [{53,127,191,211},{53,127,191,211,383},{53,127,191,211,421},{53,127,191,211,431},{53,127,191,211,383,421},{53,127,191,211,421,431}] (by decide +kernel) ⟨hc1538,hc1541,hc1545,hc1546,hc1549,hc1550,True.intro⟩

theorem hc1552 : searchClosed 54 7 {53,127}=true := close_split (k:=53) (L:=7) (P:={53,127}) [{53,127},{53,127,191},{53,127,211},{53,127,191,211}] (by decide +kernel) ⟨hc1522,hc1528,hc1537,hc1551,True.intro⟩

theorem hc1553 : searchClosed 51 10 {53,71,127}=true := by decide +kernel

theorem hc1554 : searchClosed 51 10 {53,71,127,761}=true := by decide +kernel

theorem hc1555 : searchClosed 51 10 {53,71,127,953}=true := by decide +kernel

theorem hc1556 : searchClosed 52 9 {53,71,127}=true := close_split (k:=51) (L:=9) (P:={53,71,127}) [{53,71,127},{53,71,127,761},{53,71,127,953}] (by decide +kernel) ⟨hc1553,hc1554,hc1555,True.intro⟩

theorem hc1557 : searchClosed 51 10 {53,71,127,283}=true := by decide +kernel

theorem hc1558 : searchClosed 51 10 {53,71,127,283,761}=true := by decide +kernel

theorem hc1559 : searchClosed 51 10 {53,71,127,283,953}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
