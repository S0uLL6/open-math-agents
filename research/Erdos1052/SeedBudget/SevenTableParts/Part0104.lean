import SeedBudget.SevenTableParts.Part0103

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1800 : searchClosed 50 11 {47,53,191,211,383,421,563,1531}=true := by decide +kernel

theorem hc1801 : searchClosed 51 10 {47,53,191,211,383,421,563}=true := close_split (k:=50) (L:=10) (P:={47,53,191,211,383,421,563}) [{47,53,191,211,383,421,563},{47,53,191,211,383,421,563,1531}] (by decide +kernel) ⟨hc1799,hc1800,True.intro⟩

theorem hc1802 : searchClosed 51 10 {47,53,191,211,383,421,751}=true := by decide +kernel

theorem hc1803 : searchClosed 52 9 {47,53,191,211,383,421}=true := close_split (k:=51) (L:=9) (P:={47,53,191,211,383,421}) [{47,53,191,211,383,421},{47,53,191,211,383,421,563},{47,53,191,211,383,421,751}] (by decide +kernel) ⟨hc1798,hc1801,hc1802,True.intro⟩

theorem hc1804 : searchClosed 50 11 {47,53,191,211,281,383,421}=true := by decide +kernel

theorem hc1805 : searchClosed 50 11 {47,53,191,211,281,383,421,1123}=true := by decide +kernel

theorem hc1806 : searchClosed 49 12 {47,53,191,211,281,383,421,1531}=true := by decide +kernel

theorem hc1807 : searchClosed 49 12 {47,53,191,211,281,383,421,1531,3061}=true := by decide +kernel

theorem hc1808 : searchClosed 50 11 {47,53,191,211,281,383,421,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,191,211,281,383,421,1531}) [{47,53,191,211,281,383,421,1531},{47,53,191,211,281,383,421,1531,3061}] (by decide +kernel) ⟨hc1806,hc1807,True.intro⟩

theorem hc1809 : searchClosed 49 12 {47,53,191,211,281,383,421,1123,1531}=true := by decide +kernel

theorem hc1810 : searchClosed 49 12 {47,53,191,211,281,383,421,1123,1531,3061}=true := by decide +kernel

theorem hc1811 : searchClosed 50 11 {47,53,191,211,281,383,421,1123,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,191,211,281,383,421,1123,1531}) [{47,53,191,211,281,383,421,1123,1531},{47,53,191,211,281,383,421,1123,1531,3061}] (by decide +kernel) ⟨hc1809,hc1810,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
