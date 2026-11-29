import SeedBudget.SevenTableParts.Part0097

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1680 : searchClosed 52 9 {47,53,281}=true := close_split (k:=51) (L:=9) (P:={47,53,281}) [{47,53,281},{47,53,281,953}] (by decide +kernel) ⟨hc1678,hc1679,True.intro⟩

theorem hc1681 : searchClosed 51 10 {47,53,317}=true := by decide +kernel

theorem hc1682 : searchClosed 51 10 {47,53,317,563}=true := by decide +kernel

theorem hc1683 : searchClosed 51 10 {47,53,317,751}=true := by decide +kernel

theorem hc1684 : searchClosed 52 9 {47,53,317}=true := close_split (k:=51) (L:=9) (P:={47,53,317}) [{47,53,317},{47,53,317,563},{47,53,317,751}] (by decide +kernel) ⟨hc1681,hc1682,hc1683,True.intro⟩

theorem hc1685 : searchClosed 51 10 {47,53,383}=true := by decide +kernel

theorem hc1686 : searchClosed 51 10 {47,53,383,563}=true := by decide +kernel

theorem hc1687 : searchClosed 51 10 {47,53,383,751}=true := by decide +kernel

theorem hc1688 : searchClosed 51 10 {47,53,383,953}=true := by decide +kernel

theorem hc1689 : searchClosed 51 10 {47,53,383,751,953}=true := by decide +kernel

theorem hc1690 : searchClosed 52 9 {47,53,383}=true := close_split (k:=51) (L:=9) (P:={47,53,383}) [{47,53,383},{47,53,383,563},{47,53,383,751},{47,53,383,953},{47,53,383,751,953}] (by decide +kernel) ⟨hc1685,hc1686,hc1687,hc1688,hc1689,True.intro⟩

theorem hc1691 : searchClosed 52 9 {47,53,431}=true := by decide +kernel

theorem hc1692 : searchClosed 52 9 {47,53,281,317}=true := by decide +kernel

theorem hc1693 : searchClosed 52 9 {47,53,281,383}=true := by decide +kernel

theorem hc1694 : searchClosed 51 10 {47,53,317,383}=true := by decide +kernel

theorem hc1695 : searchClosed 51 10 {47,53,317,383,563}=true := by decide +kernel

theorem hc1696 : searchClosed 51 10 {47,53,317,383,751}=true := by decide +kernel

theorem hc1697 : searchClosed 52 9 {47,53,317,383}=true := close_split (k:=51) (L:=9) (P:={47,53,317,383}) [{47,53,317,383},{47,53,317,383,563},{47,53,317,383,751}] (by decide +kernel) ⟨hc1694,hc1695,hc1696,True.intro⟩

theorem hc1698 : searchClosed 52 9 {47,53,281,317,383}=true := by decide +kernel

theorem hc1699 : searchClosed 53 8 {47,53}=true := close_split (k:=52) (L:=8) (P:={47,53}) [{47,53},{47,53,281},{47,53,317},{47,53,383},{47,53,431},{47,53,281,317},{47,53,281,383},{47,53,317,383},{47,53,281,317,383}] (by decide +kernel) ⟨hc1677,hc1680,hc1684,hc1690,hc1691,hc1692,hc1693,hc1697,hc1698,True.intro⟩

theorem hc1700 : searchClosed 51 10 {47,53,191}=true := by decide +kernel

theorem hc1701 : searchClosed 51 10 {47,53,191,563}=true := by decide +kernel

theorem hc1702 : searchClosed 51 10 {47,53,191,751}=true := by decide +kernel

theorem hc1703 : searchClosed 51 10 {47,53,191,953}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
