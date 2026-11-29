import SeedBudget.HalfTableParts.Part022

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc516 : searchClosed 24 9 {47,71,127,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,283,383}) [{47,71,127,283,383},{47,71,127,283,383,563},{47,71,127,283,383,751},{47,71,127,283,383,761},{47,71,127,283,383,563,761},{47,71,127,283,383,751,761}] (by decide +kernel) ⟨hc484,hc491,hc502,hc507,hc510,hc515,True.intro⟩

theorem hc517 : searchClosed 23 10 {47,71,127,283,431}=true := by decide +kernel

theorem hc518 : searchClosed 23 10 {47,71,127,283,431,751}=true := by decide +kernel

theorem hc519 : searchClosed 24 9 {47,71,127,283,431}=true := close_split (k:=23) (L:=9) (P:={47,71,127,283,431}) [{47,71,127,283,431},{47,71,127,283,431,751}] (by decide +kernel) ⟨hc517,hc518,True.intro⟩

theorem hc520 : searchClosed 22 11 {47,71,127,281,283,383}=true := by decide +kernel

theorem hc521 : searchClosed 22 11 {47,71,127,281,283,383,1123}=true := by decide +kernel

theorem hc522 : searchClosed 22 11 {47,71,127,281,283,383,1523}=true := by decide +kernel

theorem hc523 : searchClosed 22 11 {47,71,127,281,283,383,1531}=true := by decide +kernel

theorem hc524 : searchClosed 22 11 {47,71,127,281,283,383,1697}=true := by decide +kernel

theorem hc525 : searchClosed 22 11 {47,71,127,281,283,383,1123,1523}=true := by decide +kernel

theorem hc526 : searchClosed 22 11 {47,71,127,281,283,383,1123,1531}=true := by decide +kernel

theorem hc527 : searchClosed 22 11 {47,71,127,281,283,383,1123,1697}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
