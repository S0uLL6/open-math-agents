import SeedBudget.HalfTableParts.Part027

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc576 : searchClosed 22 11 {47,71,127,191,383,1531}=true := by decide +kernel

theorem hc577 : searchClosed 22 11 {47,71,127,191,383,1523,1531}=true := by decide +kernel

theorem hc578 : searchClosed 23 10 {47,71,127,191,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,383}) [{47,71,127,191,383},{47,71,127,191,383,1523},{47,71,127,191,383,1531},{47,71,127,191,383,1523,1531}] (by decide +kernel) ⟨hc574,hc575,hc576,hc577,True.intro⟩

theorem hc579 : searchClosed 22 11 {47,71,127,191,383,563}=true := by decide +kernel

theorem hc580 : searchClosed 22 11 {47,71,127,191,383,563,1531}=true := by decide +kernel

theorem hc581 : searchClosed 23 10 {47,71,127,191,383,563}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,383,563}) [{47,71,127,191,383,563},{47,71,127,191,383,563,1531}] (by decide +kernel) ⟨hc579,hc580,True.intro⟩

theorem hc582 : searchClosed 22 11 {47,71,127,191,383,751}=true := by decide +kernel

theorem hc583 : searchClosed 22 11 {47,71,127,191,383,751,1523}=true := by decide +kernel

theorem hc584 : searchClosed 22 11 {47,71,127,191,383,751,1531}=true := by decide +kernel

theorem hc585 : searchClosed 22 11 {47,71,127,191,383,751,1523,1531}=true := by decide +kernel

theorem hc586 : searchClosed 23 10 {47,71,127,191,383,751}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,383,751}) [{47,71,127,191,383,751},{47,71,127,191,383,751,1523},{47,71,127,191,383,751,1531},{47,71,127,191,383,751,1523,1531}] (by decide +kernel) ⟨hc582,hc583,hc584,hc585,True.intro⟩

theorem hc587 : searchClosed 23 10 {47,71,127,191,383,761}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
