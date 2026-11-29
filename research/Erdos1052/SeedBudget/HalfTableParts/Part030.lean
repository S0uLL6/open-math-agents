import SeedBudget.HalfTableParts.Part029

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc600 : searchClosed 22 11 {47,71,127,191,281,383,1123}=true := by decide +kernel

theorem hc601 : searchClosed 22 11 {47,71,127,191,281,383,1531}=true := by decide +kernel

theorem hc602 : searchClosed 22 11 {47,71,127,191,281,383,1123,1531}=true := by decide +kernel

theorem hc603 : searchClosed 23 10 {47,71,127,191,281,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,281,383}) [{47,71,127,191,281,383},{47,71,127,191,281,383,1123},{47,71,127,191,281,383,1531},{47,71,127,191,281,383,1123,1531}] (by decide +kernel) ⟨hc599,hc600,hc601,hc602,True.intro⟩

theorem hc604 : searchClosed 24 9 {47,71,127,191,281,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191,281,383}) [{47,71,127,191,281,383}] (by decide +kernel) ⟨hc603,True.intro⟩

theorem hc605 : searchClosed 22 11 {47,71,127,191,283,383}=true := by decide +kernel

theorem hc606 : searchClosed 22 11 {47,71,127,191,283,383,1523}=true := by decide +kernel

theorem hc607 : searchClosed 22 11 {47,71,127,191,283,383,1531}=true := by decide +kernel

theorem hc608 : searchClosed 22 11 {47,71,127,191,283,383,1697}=true := by decide +kernel

theorem hc609 : searchClosed 22 11 {47,71,127,191,283,383,1523,1531}=true := by decide +kernel

theorem hc610 : searchClosed 22 11 {47,71,127,191,283,383,1531,1697}=true := by decide +kernel

theorem hc611 : searchClosed 23 10 {47,71,127,191,283,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,283,383}) [{47,71,127,191,283,383},{47,71,127,191,283,383,1523},{47,71,127,191,283,383,1531},{47,71,127,191,283,383,1697},{47,71,127,191,283,383,1523,1531},{47,71,127,191,283,383,1531,1697}] (by decide +kernel) ⟨hc605,hc606,hc607,hc608,hc609,hc610,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
