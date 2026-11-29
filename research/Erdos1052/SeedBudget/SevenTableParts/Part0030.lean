import SeedBudget.SevenTableParts.Part0029

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc648 : searchClosed 51 10 {47,71,127,647,751}=true := by decide +kernel

theorem hc649 : searchClosed 51 10 {47,71,127,751,761}=true := by decide +kernel

theorem hc650 : searchClosed 51 10 {47,71,127,751,863}=true := by decide +kernel

theorem hc651 : searchClosed 51 10 {47,71,127,761,863}=true := by decide +kernel

theorem hc652 : searchClosed 51 10 {47,71,127,751,761,863}=true := by decide +kernel

theorem hc653 : searchClosed 52 9 {47,71,127}=true := close_split (k:=51) (L:=9) (P:={47,71,127}) [{47,71,127},{47,71,127,563},{47,71,127,647},{47,71,127,751},{47,71,127,761},{47,71,127,863},{47,71,127,563,761},{47,71,127,563,863},{47,71,127,647,751},{47,71,127,751,761},{47,71,127,751,863},{47,71,127,761,863},{47,71,127,751,761,863}] (by decide +kernel) ⟨hc633,hc634,hc635,hc643,hc644,hc645,hc646,hc647,hc648,hc649,hc650,hc651,hc652,True.intro⟩

theorem hc654 : searchClosed 50 11 {47,71,127,281}=true := by decide +kernel

theorem hc655 : searchClosed 50 11 {47,71,127,281,1123}=true := by decide +kernel

theorem hc656 : searchClosed 50 11 {47,71,127,281,1151}=true := by decide +kernel

theorem hc657 : searchClosed 50 11 {47,71,127,281,1277}=true := by decide +kernel

theorem hc658 : searchClosed 50 11 {47,71,127,281,1523}=true := by decide +kernel

theorem hc659 : searchClosed 50 11 {47,71,127,281,1123,1151}=true := by decide +kernel

theorem hc660 : searchClosed 50 11 {47,71,127,281,1123,1277}=true := by decide +kernel

theorem hc661 : searchClosed 50 11 {47,71,127,281,1123,1523}=true := by decide +kernel

theorem hc662 : searchClosed 50 11 {47,71,127,281,1151,1523}=true := by decide +kernel

theorem hc663 : searchClosed 50 11 {47,71,127,281,1277,1523}=true := by decide +kernel

theorem hc664 : searchClosed 50 11 {47,71,127,281,1123,1151,1523}=true := by decide +kernel

theorem hc665 : searchClosed 50 11 {47,71,127,281,1123,1277,1523}=true := by decide +kernel

theorem hc666 : searchClosed 51 10 {47,71,127,281}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281}) [{47,71,127,281},{47,71,127,281,1123},{47,71,127,281,1151},{47,71,127,281,1277},{47,71,127,281,1523},{47,71,127,281,1123,1151},{47,71,127,281,1123,1277},{47,71,127,281,1123,1523},{47,71,127,281,1151,1523},{47,71,127,281,1277,1523},{47,71,127,281,1123,1151,1523},{47,71,127,281,1123,1277,1523}] (by decide +kernel) ⟨hc654,hc655,hc656,hc657,hc658,hc659,hc660,hc661,hc662,hc663,hc664,hc665,True.intro⟩

theorem hc667 : searchClosed 51 10 {47,71,127,281,761}=true := by decide +kernel

theorem hc668 : searchClosed 51 10 {47,71,127,281,863}=true := by decide +kernel

theorem hc669 : searchClosed 52 9 {47,71,127,281}=true := close_split (k:=51) (L:=9) (P:={47,71,127,281}) [{47,71,127,281},{47,71,127,281,761},{47,71,127,281,863}] (by decide +kernel) ⟨hc666,hc667,hc668,True.intro⟩

theorem hc670 : searchClosed 50 11 {47,71,127,283}=true := by decide +kernel

theorem hc671 : searchClosed 50 11 {47,71,127,283,1151}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
