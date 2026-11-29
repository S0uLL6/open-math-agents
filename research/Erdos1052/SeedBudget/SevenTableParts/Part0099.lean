import SeedBudget.SevenTableParts.Part0098

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1704 : searchClosed 51 10 {47,53,191,751,953}=true := by decide +kernel

theorem hc1705 : searchClosed 52 9 {47,53,191}=true := close_split (k:=51) (L:=9) (P:={47,53,191}) [{47,53,191},{47,53,191,563},{47,53,191,751},{47,53,191,953},{47,53,191,751,953}] (by decide +kernel) ⟨hc1700,hc1701,hc1702,hc1703,hc1704,True.intro⟩

theorem hc1706 : searchClosed 52 9 {47,53,191,281}=true := by decide +kernel

theorem hc1707 : searchClosed 51 10 {47,53,191,317}=true := by decide +kernel

theorem hc1708 : searchClosed 51 10 {47,53,191,317,563}=true := by decide +kernel

theorem hc1709 : searchClosed 51 10 {47,53,191,317,751}=true := by decide +kernel

theorem hc1710 : searchClosed 52 9 {47,53,191,317}=true := close_split (k:=51) (L:=9) (P:={47,53,191,317}) [{47,53,191,317},{47,53,191,317,563},{47,53,191,317,751}] (by decide +kernel) ⟨hc1707,hc1708,hc1709,True.intro⟩

theorem hc1711 : searchClosed 51 10 {47,53,191,383}=true := by decide +kernel

theorem hc1712 : searchClosed 51 10 {47,53,191,383,563}=true := by decide +kernel

theorem hc1713 : searchClosed 51 10 {47,53,191,383,751}=true := by decide +kernel

theorem hc1714 : searchClosed 52 9 {47,53,191,383}=true := close_split (k:=51) (L:=9) (P:={47,53,191,383}) [{47,53,191,383},{47,53,191,383,563},{47,53,191,383,751}] (by decide +kernel) ⟨hc1711,hc1712,hc1713,True.intro⟩

theorem hc1715 : searchClosed 52 9 {47,53,191,281,317}=true := by decide +kernel

theorem hc1716 : searchClosed 50 11 {47,53,191,281,383}=true := by decide +kernel

theorem hc1717 : searchClosed 50 11 {47,53,191,281,383,1123}=true := by decide +kernel

theorem hc1718 : searchClosed 50 11 {47,53,191,281,383,1531}=true := by decide +kernel

theorem hc1719 : searchClosed 50 11 {47,53,191,281,383,1123,1531}=true := by decide +kernel

theorem hc1720 : searchClosed 51 10 {47,53,191,281,383}=true := close_split (k:=50) (L:=10) (P:={47,53,191,281,383}) [{47,53,191,281,383},{47,53,191,281,383,1123},{47,53,191,281,383,1531},{47,53,191,281,383,1123,1531}] (by decide +kernel) ⟨hc1716,hc1717,hc1718,hc1719,True.intro⟩

theorem hc1721 : searchClosed 52 9 {47,53,191,281,383}=true := close_split (k:=51) (L:=9) (P:={47,53,191,281,383}) [{47,53,191,281,383}] (by decide +kernel) ⟨hc1720,True.intro⟩

theorem hc1722 : searchClosed 51 10 {47,53,191,317,383}=true := by decide +kernel

theorem hc1723 : searchClosed 51 10 {47,53,191,317,383,751}=true := by decide +kernel

theorem hc1724 : searchClosed 52 9 {47,53,191,317,383}=true := close_split (k:=51) (L:=9) (P:={47,53,191,317,383}) [{47,53,191,317,383},{47,53,191,317,383,751}] (by decide +kernel) ⟨hc1722,hc1723,True.intro⟩

theorem hc1725 : searchClosed 53 8 {47,53,191}=true := close_split (k:=52) (L:=8) (P:={47,53,191}) [{47,53,191},{47,53,191,281},{47,53,191,317},{47,53,191,383},{47,53,191,281,317},{47,53,191,281,383},{47,53,191,317,383}] (by decide +kernel) ⟨hc1705,hc1706,hc1710,hc1714,hc1715,hc1721,hc1724,True.intro⟩

theorem hc1726 : searchClosed 51 10 {47,53,211}=true := by decide +kernel

theorem hc1727 : searchClosed 51 10 {47,53,211,563}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
