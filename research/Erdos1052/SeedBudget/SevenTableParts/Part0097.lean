import SeedBudget.SevenTableParts.Part0096

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1656 : searchClosed 51 10 {53,107,127,211,641}=true := by decide +kernel

theorem hc1657 : searchClosed 51 10 {53,107,127,211,761}=true := by decide +kernel

theorem hc1658 : searchClosed 52 9 {53,107,127,211}=true := close_split (k:=51) (L:=9) (P:={53,107,127,211}) [{53,107,127,211},{53,107,127,211,641},{53,107,127,211,761}] (by decide +kernel) ⟨hc1655,hc1656,hc1657,True.intro⟩

theorem hc1659 : searchClosed 52 9 {53,107,127,211,383}=true := by decide +kernel

theorem hc1660 : searchClosed 51 10 {53,107,127,211,421}=true := by decide +kernel

theorem hc1661 : searchClosed 51 10 {53,107,127,211,421,641}=true := by decide +kernel

theorem hc1662 : searchClosed 51 10 {53,107,127,211,421,761}=true := by decide +kernel

theorem hc1663 : searchClosed 52 9 {53,107,127,211,421}=true := close_split (k:=51) (L:=9) (P:={53,107,127,211,421}) [{53,107,127,211,421},{53,107,127,211,421,641},{53,107,127,211,421,761}] (by decide +kernel) ⟨hc1660,hc1661,hc1662,True.intro⟩

theorem hc1664 : searchClosed 52 9 {53,107,127,211,383,421}=true := by decide +kernel

theorem hc1665 : searchClosed 53 8 {53,107,127,211}=true := close_split (k:=52) (L:=8) (P:={53,107,127,211}) [{53,107,127,211},{53,107,127,211,383},{53,107,127,211,421},{53,107,127,211,383,421}] (by decide +kernel) ⟨hc1658,hc1659,hc1663,hc1664,True.intro⟩

theorem hc1666 : searchClosed 53 8 {53,107,127,191,211}=true := by decide +kernel

theorem hc1667 : searchClosed 54 7 {53,107,127}=true := close_split (k:=53) (L:=7) (P:={53,107,127}) [{53,107,127},{53,107,127,191},{53,107,127,211},{53,107,127,191,211}] (by decide +kernel) ⟨hc1653,hc1654,hc1665,hc1666,True.intro⟩

theorem hc1668 : searchClosed 55 6 {53}=true := close_split (k:=54) (L:=6) (P:={53}) [{53},{53,71},{53,107},{53,127},{53,71,127},{53,107,127}] (by decide +kernel) ⟨hc1460,hc1495,hc1507,hc1552,hc1649,hc1667,True.intro⟩

theorem hc1669 : searchClosed 51 10 {47,53}=true := by decide +kernel

theorem hc1670 : searchClosed 51 10 {47,53,563}=true := by decide +kernel

theorem hc1671 : searchClosed 51 10 {47,53,751}=true := by decide +kernel

theorem hc1672 : searchClosed 51 10 {47,53,863}=true := by decide +kernel

theorem hc1673 : searchClosed 51 10 {47,53,953}=true := by decide +kernel

theorem hc1674 : searchClosed 51 10 {47,53,563,953}=true := by decide +kernel

theorem hc1675 : searchClosed 51 10 {47,53,751,863}=true := by decide +kernel

theorem hc1676 : searchClosed 51 10 {47,53,751,953}=true := by decide +kernel

theorem hc1677 : searchClosed 52 9 {47,53}=true := close_split (k:=51) (L:=9) (P:={47,53}) [{47,53},{47,53,563},{47,53,751},{47,53,863},{47,53,953},{47,53,563,953},{47,53,751,863},{47,53,751,953}] (by decide +kernel) ⟨hc1669,hc1670,hc1671,hc1672,hc1673,hc1674,hc1675,hc1676,True.intro⟩

theorem hc1678 : searchClosed 51 10 {47,53,281}=true := by decide +kernel

theorem hc1679 : searchClosed 51 10 {47,53,281,953}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
