import SeedBudget.SevenTableParts.Part0086

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1512 : searchClosed 51 10 {53,127,953}=true := by decide +kernel

theorem hc1513 : searchClosed 51 10 {53,127,761,863}=true := by decide +kernel

theorem hc1514 : searchClosed 51 10 {53,127,761,953}=true := by decide +kernel

theorem hc1515 : searchClosed 52 9 {53,127}=true := close_split (k:=51) (L:=9) (P:={53,127}) [{53,127},{53,127,647},{53,127,761},{53,127,863},{53,127,953},{53,127,761,863},{53,127,761,953}] (by decide +kernel) ⟨hc1508,hc1509,hc1510,hc1511,hc1512,hc1513,hc1514,True.intro⟩

theorem hc1516 : searchClosed 52 9 {53,127,317}=true := by decide +kernel

theorem hc1517 : searchClosed 52 9 {53,127,383}=true := by decide +kernel

theorem hc1518 : searchClosed 52 9 {53,127,431}=true := by decide +kernel

theorem hc1519 : searchClosed 52 9 {53,127,317,383}=true := by decide +kernel

theorem hc1520 : searchClosed 52 9 {53,127,317,431}=true := by decide +kernel

theorem hc1521 : searchClosed 52 9 {53,127,383,431}=true := by decide +kernel

theorem hc1522 : searchClosed 53 8 {53,127}=true := close_split (k:=52) (L:=8) (P:={53,127}) [{53,127},{53,127,317},{53,127,383},{53,127,431},{53,127,317,383},{53,127,317,431},{53,127,383,431}] (by decide +kernel) ⟨hc1515,hc1516,hc1517,hc1518,hc1519,hc1520,hc1521,True.intro⟩

theorem hc1523 : searchClosed 52 9 {53,127,191}=true := by decide +kernel

theorem hc1524 : searchClosed 52 9 {53,127,191,317}=true := by decide +kernel

theorem hc1525 : searchClosed 52 9 {53,127,191,383}=true := by decide +kernel

theorem hc1526 : searchClosed 52 9 {53,127,191,431}=true := by decide +kernel

theorem hc1527 : searchClosed 52 9 {53,127,191,317,383}=true := by decide +kernel

theorem hc1528 : searchClosed 53 8 {53,127,191}=true := close_split (k:=52) (L:=8) (P:={53,127,191}) [{53,127,191},{53,127,191,317},{53,127,191,383},{53,127,191,431},{53,127,191,317,383}] (by decide +kernel) ⟨hc1523,hc1524,hc1525,hc1526,hc1527,True.intro⟩

theorem hc1529 : searchClosed 52 9 {53,127,211}=true := by decide +kernel

theorem hc1530 : searchClosed 52 9 {53,127,211,383}=true := by decide +kernel

theorem hc1531 : searchClosed 52 9 {53,127,211,421}=true := by decide +kernel

theorem hc1532 : searchClosed 52 9 {53,127,211,431}=true := by decide +kernel

theorem hc1533 : searchClosed 52 9 {53,127,211,383,421}=true := by decide +kernel

theorem hc1534 : searchClosed 52 9 {53,127,211,383,431}=true := by decide +kernel

theorem hc1535 : searchClosed 52 9 {53,127,211,421,431}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
