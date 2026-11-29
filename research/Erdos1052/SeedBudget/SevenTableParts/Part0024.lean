import SeedBudget.SevenTableParts.Part0023

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc516 : searchClosed 51 10 {47,127,191,383,563,863}=true := by decide +kernel

theorem hc517 : searchClosed 51 10 {47,127,191,383,647,751}=true := by decide +kernel

theorem hc518 : searchClosed 51 10 {47,127,191,383,751,761}=true := by decide +kernel

theorem hc519 : searchClosed 51 10 {47,127,191,383,751,863}=true := by decide +kernel

theorem hc520 : searchClosed 51 10 {47,127,191,383,761,863}=true := by decide +kernel

theorem hc521 : searchClosed 51 10 {47,127,191,383,751,761,863}=true := by decide +kernel

theorem hc522 : searchClosed 52 9 {47,127,191,383}=true := close_split (k:=51) (L:=9) (P:={47,127,191,383}) [{47,127,191,383},{47,127,191,383,563},{47,127,191,383,647},{47,127,191,383,751},{47,127,191,383,761},{47,127,191,383,863},{47,127,191,383,563,761},{47,127,191,383,563,863},{47,127,191,383,647,751},{47,127,191,383,751,761},{47,127,191,383,751,863},{47,127,191,383,761,863},{47,127,191,383,751,761,863}] (by decide +kernel) ⟨hc494,hc503,hc504,hc512,hc513,hc514,hc515,hc516,hc517,hc518,hc519,hc520,hc521,True.intro⟩

theorem hc523 : searchClosed 51 10 {47,127,191,431}=true := by decide +kernel

theorem hc524 : searchClosed 51 10 {47,127,191,431,563}=true := by decide +kernel

theorem hc525 : searchClosed 51 10 {47,127,191,431,751}=true := by decide +kernel

theorem hc526 : searchClosed 51 10 {47,127,191,431,761}=true := by decide +kernel

theorem hc527 : searchClosed 51 10 {47,127,191,431,563,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
