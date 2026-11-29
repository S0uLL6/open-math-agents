import SeedBudget.SevenTableParts.Part0102

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1788 : searchClosed 51 10 {47,53,191,211,421,563}=true := by decide +kernel

theorem hc1789 : searchClosed 51 10 {47,53,191,211,421,751}=true := by decide +kernel

theorem hc1790 : searchClosed 52 9 {47,53,191,211,421}=true := close_split (k:=51) (L:=9) (P:={47,53,191,211,421}) [{47,53,191,211,421},{47,53,191,211,421,563},{47,53,191,211,421,751}] (by decide +kernel) ⟨hc1787,hc1788,hc1789,True.intro⟩

theorem hc1791 : searchClosed 50 11 {47,53,191,211,281,383}=true := by decide +kernel

theorem hc1792 : searchClosed 50 11 {47,53,191,211,281,383,1123}=true := by decide +kernel

theorem hc1793 : searchClosed 50 11 {47,53,191,211,281,383,1531}=true := by decide +kernel

theorem hc1794 : searchClosed 50 11 {47,53,191,211,281,383,1123,1531}=true := by decide +kernel

theorem hc1795 : searchClosed 51 10 {47,53,191,211,281,383}=true := close_split (k:=50) (L:=10) (P:={47,53,191,211,281,383}) [{47,53,191,211,281,383},{47,53,191,211,281,383,1123},{47,53,191,211,281,383,1531},{47,53,191,211,281,383,1123,1531}] (by decide +kernel) ⟨hc1791,hc1792,hc1793,hc1794,True.intro⟩

theorem hc1796 : searchClosed 52 9 {47,53,191,211,281,383}=true := close_split (k:=51) (L:=9) (P:={47,53,191,211,281,383}) [{47,53,191,211,281,383}] (by decide +kernel) ⟨hc1795,True.intro⟩

theorem hc1797 : searchClosed 52 9 {47,53,191,211,281,421}=true := by decide +kernel

theorem hc1798 : searchClosed 51 10 {47,53,191,211,383,421}=true := by decide +kernel

theorem hc1799 : searchClosed 50 11 {47,53,191,211,383,421,563}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
