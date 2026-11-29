import SeedBudget.SevenTableParts.Part0087

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1536 : searchClosed 52 9 {53,127,211,383,421,431}=true := by decide +kernel

theorem hc1537 : searchClosed 53 8 {53,127,211}=true := close_split (k:=52) (L:=8) (P:={53,127,211}) [{53,127,211},{53,127,211,383},{53,127,211,421},{53,127,211,431},{53,127,211,383,421},{53,127,211,383,431},{53,127,211,421,431},{53,127,211,383,421,431}] (by decide +kernel) ⟨hc1529,hc1530,hc1531,hc1532,hc1533,hc1534,hc1535,hc1536,True.intro⟩

theorem hc1538 : searchClosed 52 9 {53,127,191,211}=true := by decide +kernel

theorem hc1539 : searchClosed 51 10 {53,127,191,211,383}=true := by decide +kernel

theorem hc1540 : searchClosed 51 10 {53,127,191,211,383,761}=true := by decide +kernel

theorem hc1541 : searchClosed 52 9 {53,127,191,211,383}=true := close_split (k:=51) (L:=9) (P:={53,127,191,211,383}) [{53,127,191,211,383},{53,127,191,211,383,761}] (by decide +kernel) ⟨hc1539,hc1540,True.intro⟩

theorem hc1542 : searchClosed 51 10 {53,127,191,211,421}=true := by decide +kernel

theorem hc1543 : searchClosed 51 10 {53,127,191,211,421,761}=true := by decide +kernel

theorem hc1544 : searchClosed 51 10 {53,127,191,211,421,863}=true := by decide +kernel

theorem hc1545 : searchClosed 52 9 {53,127,191,211,421}=true := close_split (k:=51) (L:=9) (P:={53,127,191,211,421}) [{53,127,191,211,421},{53,127,191,211,421,761},{53,127,191,211,421,863}] (by decide +kernel) ⟨hc1542,hc1543,hc1544,True.intro⟩

theorem hc1546 : searchClosed 52 9 {53,127,191,211,431}=true := by decide +kernel

theorem hc1547 : searchClosed 51 10 {53,127,191,211,383,421}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
