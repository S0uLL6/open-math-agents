import SeedBudget.HalfTableParts.Part030

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc612 : searchClosed 22 11 {47,71,127,191,283,383,563}=true := by decide +kernel

theorem hc613 : searchClosed 22 11 {47,71,127,191,283,383,563,1531}=true := by decide +kernel

theorem hc614 : searchClosed 23 10 {47,71,127,191,283,383,563}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,283,383,563}) [{47,71,127,191,283,383,563},{47,71,127,191,283,383,563,1531}] (by decide +kernel) ⟨hc612,hc613,True.intro⟩

theorem hc615 : searchClosed 22 11 {47,71,127,191,283,383,751}=true := by decide +kernel

theorem hc616 : searchClosed 22 11 {47,71,127,191,283,383,751,1523}=true := by decide +kernel

theorem hc617 : searchClosed 22 11 {47,71,127,191,283,383,751,1531}=true := by decide +kernel

theorem hc618 : searchClosed 22 11 {47,71,127,191,283,383,751,1697}=true := by decide +kernel

theorem hc619 : searchClosed 22 11 {47,71,127,191,283,383,751,1523,1531}=true := by decide +kernel

theorem hc620 : searchClosed 22 11 {47,71,127,191,283,383,751,1531,1697}=true := by decide +kernel

theorem hc621 : searchClosed 23 10 {47,71,127,191,283,383,751}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,283,383,751}) [{47,71,127,191,283,383,751},{47,71,127,191,283,383,751,1523},{47,71,127,191,283,383,751,1531},{47,71,127,191,283,383,751,1697},{47,71,127,191,283,383,751,1523,1531},{47,71,127,191,283,383,751,1531,1697}] (by decide +kernel) ⟨hc615,hc616,hc617,hc618,hc619,hc620,True.intro⟩

theorem hc622 : searchClosed 23 10 {47,71,127,191,283,383,761}=true := by decide +kernel

theorem hc623 : searchClosed 23 10 {47,71,127,191,283,383,751,761}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
