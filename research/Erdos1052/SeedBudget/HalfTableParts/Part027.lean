import SeedBudget.HalfTableParts.Part026

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc564 : searchClosed 22 11 {47,71,127,191,283,751}=true := by decide +kernel

theorem hc565 : searchClosed 22 11 {47,71,127,191,283,751,1151}=true := by decide +kernel

theorem hc566 : searchClosed 22 11 {47,71,127,191,283,751,1523}=true := by decide +kernel

theorem hc567 : searchClosed 22 11 {47,71,127,191,283,751,1697}=true := by decide +kernel

theorem hc568 : searchClosed 22 11 {47,71,127,191,283,751,1523,1697}=true := by decide +kernel

theorem hc569 : searchClosed 23 10 {47,71,127,191,283,751}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,283,751}) [{47,71,127,191,283,751},{47,71,127,191,283,751,1151},{47,71,127,191,283,751,1523},{47,71,127,191,283,751,1697},{47,71,127,191,283,751,1523,1697}] (by decide +kernel) ⟨hc564,hc565,hc566,hc567,hc568,True.intro⟩

theorem hc570 : searchClosed 23 10 {47,71,127,191,283,761}=true := by decide +kernel

theorem hc571 : searchClosed 23 10 {47,71,127,191,283,563,761}=true := by decide +kernel

theorem hc572 : searchClosed 23 10 {47,71,127,191,283,751,761}=true := by decide +kernel

theorem hc573 : searchClosed 24 9 {47,71,127,191,283}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191,283}) [{47,71,127,191,283},{47,71,127,191,283,563},{47,71,127,191,283,751},{47,71,127,191,283,761},{47,71,127,191,283,563,761},{47,71,127,191,283,751,761}] (by decide +kernel) ⟨hc559,hc563,hc569,hc570,hc571,hc572,True.intro⟩

theorem hc574 : searchClosed 22 11 {47,71,127,191,383}=true := by decide +kernel

theorem hc575 : searchClosed 22 11 {47,71,127,191,383,1523}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
