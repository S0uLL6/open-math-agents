import SeedBudget.SevenTableParts.Part0101

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1776 : searchClosed 52 9 {47,53,191,211,281}=true := close_split (k:=51) (L:=9) (P:={47,53,191,211,281}) [{47,53,191,211,281}] (by decide +kernel) ⟨hc1775,True.intro⟩

theorem hc1777 : searchClosed 50 11 {47,53,191,211,383}=true := by decide +kernel

theorem hc1778 : searchClosed 50 11 {47,53,191,211,383,1531}=true := by decide +kernel

theorem hc1779 : searchClosed 51 10 {47,53,191,211,383}=true := close_split (k:=50) (L:=10) (P:={47,53,191,211,383}) [{47,53,191,211,383},{47,53,191,211,383,1531}] (by decide +kernel) ⟨hc1777,hc1778,True.intro⟩

theorem hc1780 : searchClosed 50 11 {47,53,191,211,383,563}=true := by decide +kernel

theorem hc1781 : searchClosed 50 11 {47,53,191,211,383,563,1531}=true := by decide +kernel

theorem hc1782 : searchClosed 51 10 {47,53,191,211,383,563}=true := close_split (k:=50) (L:=10) (P:={47,53,191,211,383,563}) [{47,53,191,211,383,563},{47,53,191,211,383,563,1531}] (by decide +kernel) ⟨hc1780,hc1781,True.intro⟩

theorem hc1783 : searchClosed 50 11 {47,53,191,211,383,751}=true := by decide +kernel

theorem hc1784 : searchClosed 50 11 {47,53,191,211,383,751,1531}=true := by decide +kernel

theorem hc1785 : searchClosed 51 10 {47,53,191,211,383,751}=true := close_split (k:=50) (L:=10) (P:={47,53,191,211,383,751}) [{47,53,191,211,383,751},{47,53,191,211,383,751,1531}] (by decide +kernel) ⟨hc1783,hc1784,True.intro⟩

theorem hc1786 : searchClosed 52 9 {47,53,191,211,383}=true := close_split (k:=51) (L:=9) (P:={47,53,191,211,383}) [{47,53,191,211,383},{47,53,191,211,383,563},{47,53,191,211,383,751}] (by decide +kernel) ⟨hc1779,hc1782,hc1785,True.intro⟩

theorem hc1787 : searchClosed 51 10 {47,53,191,211,421}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
