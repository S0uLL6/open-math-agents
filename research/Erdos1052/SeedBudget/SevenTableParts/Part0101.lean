import SeedBudget.SevenTableParts.Part0100

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1752 : searchClosed 50 11 {47,53,211,383,421,563}=true := by decide +kernel

theorem hc1753 : searchClosed 50 11 {47,53,211,383,421,563,1531}=true := by decide +kernel

theorem hc1754 : searchClosed 51 10 {47,53,211,383,421,563}=true := close_split (k:=50) (L:=10) (P:={47,53,211,383,421,563}) [{47,53,211,383,421,563},{47,53,211,383,421,563,1531}] (by decide +kernel) ⟨hc1752,hc1753,True.intro⟩

theorem hc1755 : searchClosed 50 11 {47,53,211,383,421,751}=true := by decide +kernel

theorem hc1756 : searchClosed 50 11 {47,53,211,383,421,751,1151}=true := by decide +kernel

theorem hc1757 : searchClosed 50 11 {47,53,211,383,421,751,1531}=true := by decide +kernel

theorem hc1758 : searchClosed 50 11 {47,53,211,383,421,751,1151,1531}=true := by decide +kernel

theorem hc1759 : searchClosed 51 10 {47,53,211,383,421,751}=true := close_split (k:=50) (L:=10) (P:={47,53,211,383,421,751}) [{47,53,211,383,421,751},{47,53,211,383,421,751,1151},{47,53,211,383,421,751,1531},{47,53,211,383,421,751,1151,1531}] (by decide +kernel) ⟨hc1755,hc1756,hc1757,hc1758,True.intro⟩

theorem hc1760 : searchClosed 52 9 {47,53,211,383,421}=true := close_split (k:=51) (L:=9) (P:={47,53,211,383,421}) [{47,53,211,383,421},{47,53,211,383,421,563},{47,53,211,383,421,751}] (by decide +kernel) ⟨hc1751,hc1754,hc1759,True.intro⟩

theorem hc1761 : searchClosed 52 9 {47,53,211,421,431}=true := by decide +kernel

theorem hc1762 : searchClosed 50 11 {47,53,211,281,383,421}=true := by decide +kernel

theorem hc1763 : searchClosed 50 11 {47,53,211,281,383,421,1123}=true := by decide +kernel

theorem hc1764 : searchClosed 50 11 {47,53,211,281,383,421,1531}=true := by decide +kernel

theorem hc1765 : searchClosed 50 11 {47,53,211,281,383,421,1123,1531}=true := by decide +kernel

theorem hc1766 : searchClosed 51 10 {47,53,211,281,383,421}=true := close_split (k:=50) (L:=10) (P:={47,53,211,281,383,421}) [{47,53,211,281,383,421},{47,53,211,281,383,421,1123},{47,53,211,281,383,421,1531},{47,53,211,281,383,421,1123,1531}] (by decide +kernel) ⟨hc1762,hc1763,hc1764,hc1765,True.intro⟩

theorem hc1767 : searchClosed 52 9 {47,53,211,281,383,421}=true := close_split (k:=51) (L:=9) (P:={47,53,211,281,383,421}) [{47,53,211,281,383,421}] (by decide +kernel) ⟨hc1766,True.intro⟩

theorem hc1768 : searchClosed 53 8 {47,53,211}=true := close_split (k:=52) (L:=8) (P:={47,53,211}) [{47,53,211},{47,53,211,281},{47,53,211,383},{47,53,211,421},{47,53,211,431},{47,53,211,281,383},{47,53,211,281,421},{47,53,211,383,421},{47,53,211,421,431},{47,53,211,281,383,421}] (by decide +kernel) ⟨hc1731,hc1732,hc1736,hc1742,hc1743,hc1749,hc1750,hc1760,hc1761,hc1767,True.intro⟩

theorem hc1769 : searchClosed 51 10 {47,53,191,211}=true := by decide +kernel

theorem hc1770 : searchClosed 51 10 {47,53,191,211,563}=true := by decide +kernel

theorem hc1771 : searchClosed 51 10 {47,53,191,211,751}=true := by decide +kernel

theorem hc1772 : searchClosed 52 9 {47,53,191,211}=true := close_split (k:=51) (L:=9) (P:={47,53,191,211}) [{47,53,191,211},{47,53,191,211,563},{47,53,191,211,751}] (by decide +kernel) ⟨hc1769,hc1770,hc1771,True.intro⟩

theorem hc1773 : searchClosed 50 11 {47,53,191,211,281}=true := by decide +kernel

theorem hc1774 : searchClosed 50 11 {47,53,191,211,281,1123}=true := by decide +kernel

theorem hc1775 : searchClosed 51 10 {47,53,191,211,281}=true := close_split (k:=50) (L:=10) (P:={47,53,191,211,281}) [{47,53,191,211,281},{47,53,191,211,281,1123}] (by decide +kernel) ⟨hc1773,hc1774,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
