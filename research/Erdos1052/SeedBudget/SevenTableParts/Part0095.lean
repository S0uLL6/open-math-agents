import SeedBudget.SevenTableParts.Part0094

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1632 : searchClosed 52 9 {53,71,127,191,211,283}=true := close_split (k:=51) (L:=9) (P:={53,71,127,191,211,283}) [{53,71,127,191,211,283},{53,71,127,191,211,283,761}] (by decide +kernel) ⟨hc1630,hc1631,True.intro⟩

theorem hc1633 : searchClosed 52 9 {53,71,127,191,211,383}=true := by decide +kernel

theorem hc1634 : searchClosed 51 10 {53,71,127,191,211,421}=true := by decide +kernel

theorem hc1635 : searchClosed 51 10 {53,71,127,191,211,421,761}=true := by decide +kernel

theorem hc1636 : searchClosed 52 9 {53,71,127,191,211,421}=true := close_split (k:=51) (L:=9) (P:={53,71,127,191,211,421}) [{53,71,127,191,211,421},{53,71,127,191,211,421,761}] (by decide +kernel) ⟨hc1634,hc1635,True.intro⟩

theorem hc1637 : searchClosed 52 9 {53,71,127,191,211,283,383}=true := by decide +kernel

theorem hc1638 : searchClosed 51 10 {53,71,127,191,211,283,421}=true := by decide +kernel

theorem hc1639 : searchClosed 51 10 {53,71,127,191,211,283,421,761}=true := by decide +kernel

theorem hc1640 : searchClosed 52 9 {53,71,127,191,211,283,421}=true := close_split (k:=51) (L:=9) (P:={53,71,127,191,211,283,421}) [{53,71,127,191,211,283,421},{53,71,127,191,211,283,421,761}] (by decide +kernel) ⟨hc1638,hc1639,True.intro⟩

theorem hc1641 : searchClosed 52 9 {53,71,127,191,211,383,421}=true := by decide +kernel

theorem hc1642 : searchClosed 50 11 {53,71,127,191,211,283,383,421}=true := by decide +kernel

theorem hc1643 : searchClosed 49 12 {53,71,127,191,211,283,383,421,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
