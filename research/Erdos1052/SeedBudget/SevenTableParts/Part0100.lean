import SeedBudget.SevenTableParts.Part0099

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1728 : searchClosed 51 10 {47,53,211,751}=true := by decide +kernel

theorem hc1729 : searchClosed 51 10 {47,53,211,863}=true := by decide +kernel

theorem hc1730 : searchClosed 51 10 {47,53,211,751,863}=true := by decide +kernel

theorem hc1731 : searchClosed 52 9 {47,53,211}=true := close_split (k:=51) (L:=9) (P:={47,53,211}) [{47,53,211},{47,53,211,563},{47,53,211,751},{47,53,211,863},{47,53,211,751,863}] (by decide +kernel) ⟨hc1726,hc1727,hc1728,hc1729,hc1730,True.intro⟩

theorem hc1732 : searchClosed 52 9 {47,53,211,281}=true := by decide +kernel

theorem hc1733 : searchClosed 51 10 {47,53,211,383}=true := by decide +kernel

theorem hc1734 : searchClosed 51 10 {47,53,211,383,563}=true := by decide +kernel

theorem hc1735 : searchClosed 51 10 {47,53,211,383,751}=true := by decide +kernel

theorem hc1736 : searchClosed 52 9 {47,53,211,383}=true := close_split (k:=51) (L:=9) (P:={47,53,211,383}) [{47,53,211,383},{47,53,211,383,563},{47,53,211,383,751}] (by decide +kernel) ⟨hc1733,hc1734,hc1735,True.intro⟩

theorem hc1737 : searchClosed 51 10 {47,53,211,421}=true := by decide +kernel

theorem hc1738 : searchClosed 51 10 {47,53,211,421,563}=true := by decide +kernel

theorem hc1739 : searchClosed 51 10 {47,53,211,421,751}=true := by decide +kernel

theorem hc1740 : searchClosed 51 10 {47,53,211,421,863}=true := by decide +kernel

theorem hc1741 : searchClosed 51 10 {47,53,211,421,751,863}=true := by decide +kernel

theorem hc1742 : searchClosed 52 9 {47,53,211,421}=true := close_split (k:=51) (L:=9) (P:={47,53,211,421}) [{47,53,211,421},{47,53,211,421,563},{47,53,211,421,751},{47,53,211,421,863},{47,53,211,421,751,863}] (by decide +kernel) ⟨hc1737,hc1738,hc1739,hc1740,hc1741,True.intro⟩

theorem hc1743 : searchClosed 52 9 {47,53,211,431}=true := by decide +kernel

theorem hc1744 : searchClosed 50 11 {47,53,211,281,383}=true := by decide +kernel

theorem hc1745 : searchClosed 50 11 {47,53,211,281,383,1123}=true := by decide +kernel

theorem hc1746 : searchClosed 50 11 {47,53,211,281,383,1531}=true := by decide +kernel

theorem hc1747 : searchClosed 50 11 {47,53,211,281,383,1123,1531}=true := by decide +kernel

theorem hc1748 : searchClosed 51 10 {47,53,211,281,383}=true := close_split (k:=50) (L:=10) (P:={47,53,211,281,383}) [{47,53,211,281,383},{47,53,211,281,383,1123},{47,53,211,281,383,1531},{47,53,211,281,383,1123,1531}] (by decide +kernel) ⟨hc1744,hc1745,hc1746,hc1747,True.intro⟩

theorem hc1749 : searchClosed 52 9 {47,53,211,281,383}=true := close_split (k:=51) (L:=9) (P:={47,53,211,281,383}) [{47,53,211,281,383}] (by decide +kernel) ⟨hc1748,True.intro⟩

theorem hc1750 : searchClosed 52 9 {47,53,211,281,421}=true := by decide +kernel

theorem hc1751 : searchClosed 51 10 {47,53,211,383,421}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
