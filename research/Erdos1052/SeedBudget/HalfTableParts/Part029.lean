import SeedBudget.HalfTableParts.Part028

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc588 : searchClosed 23 10 {47,71,127,191,383,751,761}=true := by decide +kernel

theorem hc589 : searchClosed 24 9 {47,71,127,191,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191,383}) [{47,71,127,191,383},{47,71,127,191,383,563},{47,71,127,191,383,751},{47,71,127,191,383,761},{47,71,127,191,383,751,761}] (by decide +kernel) ⟨hc578,hc581,hc586,hc587,hc588,True.intro⟩

theorem hc590 : searchClosed 22 11 {47,71,127,191,281,283}=true := by decide +kernel

theorem hc591 : searchClosed 22 11 {47,71,127,191,281,283,1123}=true := by decide +kernel

theorem hc592 : searchClosed 22 11 {47,71,127,191,281,283,1523}=true := by decide +kernel

theorem hc593 : searchClosed 22 11 {47,71,127,191,281,283,1697}=true := by decide +kernel

theorem hc594 : searchClosed 22 11 {47,71,127,191,281,283,1123,1523}=true := by decide +kernel

theorem hc595 : searchClosed 22 11 {47,71,127,191,281,283,1123,1697}=true := by decide +kernel

theorem hc596 : searchClosed 23 10 {47,71,127,191,281,283}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,281,283}) [{47,71,127,191,281,283},{47,71,127,191,281,283,1123},{47,71,127,191,281,283,1523},{47,71,127,191,281,283,1697},{47,71,127,191,281,283,1123,1523},{47,71,127,191,281,283,1123,1697}] (by decide +kernel) ⟨hc590,hc591,hc592,hc593,hc594,hc595,True.intro⟩

theorem hc597 : searchClosed 23 10 {47,71,127,191,281,283,761}=true := by decide +kernel

theorem hc598 : searchClosed 24 9 {47,71,127,191,281,283}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191,281,283}) [{47,71,127,191,281,283},{47,71,127,191,281,283,761}] (by decide +kernel) ⟨hc596,hc597,True.intro⟩

theorem hc599 : searchClosed 22 11 {47,71,127,191,281,383}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
