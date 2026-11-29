import SeedBudget.HalfTableParts.Part033

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc648 : searchClosed 24 9 {47,107,127}=true := close_split (k:=23) (L:=9) (P:={47,107,127}) [{47,107,127},{47,107,127,563},{47,107,127,641},{47,107,127,751},{47,107,127,761},{47,107,127,563,641},{47,107,127,563,761},{47,107,127,641,751},{47,107,127,641,761},{47,107,127,751,761},{47,107,127,641,751,761}] (by decide +kernel) ⟨hc637,hc638,hc639,hc640,hc641,hc642,hc643,hc644,hc645,hc646,hc647,True.intro⟩

theorem hc649 : searchClosed 22 11 {47,107,127,281}=true := by decide +kernel

theorem hc650 : searchClosed 22 11 {47,107,127,281,1123}=true := by decide +kernel

theorem hc651 : searchClosed 22 11 {47,107,127,281,1283}=true := by decide +kernel

theorem hc652 : searchClosed 22 11 {47,107,127,281,1523}=true := by decide +kernel

theorem hc653 : searchClosed 22 11 {47,107,127,281,1123,1283}=true := by decide +kernel

theorem hc654 : searchClosed 22 11 {47,107,127,281,1123,1523}=true := by decide +kernel

theorem hc655 : searchClosed 23 10 {47,107,127,281}=true := close_split (k:=22) (L:=10) (P:={47,107,127,281}) [{47,107,127,281},{47,107,127,281,1123},{47,107,127,281,1283},{47,107,127,281,1523},{47,107,127,281,1123,1283},{47,107,127,281,1123,1523}] (by decide +kernel) ⟨hc649,hc650,hc651,hc652,hc653,hc654,True.intro⟩

theorem hc656 : searchClosed 23 10 {47,107,127,281,641}=true := by decide +kernel

theorem hc657 : searchClosed 23 10 {47,107,127,281,761}=true := by decide +kernel

theorem hc658 : searchClosed 24 9 {47,107,127,281}=true := close_split (k:=23) (L:=9) (P:={47,107,127,281}) [{47,107,127,281},{47,107,127,281,641},{47,107,127,281,761}] (by decide +kernel) ⟨hc655,hc656,hc657,True.intro⟩

theorem hc659 : searchClosed 22 11 {47,107,127,383}=true := by decide +kernel

theorem hc660 : searchClosed 22 11 {47,107,127,383,1283}=true := by decide +kernel

theorem hc661 : searchClosed 22 11 {47,107,127,383,1523}=true := by decide +kernel

theorem hc662 : searchClosed 22 11 {47,107,127,383,1531}=true := by decide +kernel

theorem hc663 : searchClosed 22 11 {47,107,127,383,1283,1531}=true := by decide +kernel

theorem hc664 : searchClosed 22 11 {47,107,127,383,1523,1531}=true := by decide +kernel

theorem hc665 : searchClosed 23 10 {47,107,127,383}=true := close_split (k:=22) (L:=10) (P:={47,107,127,383}) [{47,107,127,383},{47,107,127,383,1283},{47,107,127,383,1523},{47,107,127,383,1531},{47,107,127,383,1283,1531},{47,107,127,383,1523,1531}] (by decide +kernel) ⟨hc659,hc660,hc661,hc662,hc663,hc664,True.intro⟩

theorem hc666 : searchClosed 23 10 {47,107,127,383,563}=true := by decide +kernel

theorem hc667 : searchClosed 23 10 {47,107,127,383,641}=true := by decide +kernel

theorem hc668 : searchClosed 22 11 {47,107,127,383,751}=true := by decide +kernel

theorem hc669 : searchClosed 22 11 {47,107,127,383,751,1283}=true := by decide +kernel

theorem hc670 : searchClosed 22 11 {47,107,127,383,751,1523}=true := by decide +kernel

theorem hc671 : searchClosed 22 11 {47,107,127,383,751,1531}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
