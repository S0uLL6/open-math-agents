import SeedBudget.HalfTableParts.Part025

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc552 : searchClosed 23 10 {47,71,127,191,281,761}=true := by decide +kernel

theorem hc553 : searchClosed 24 9 {47,71,127,191,281}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191,281}) [{47,71,127,191,281},{47,71,127,191,281,761}] (by decide +kernel) ⟨hc551,hc552,True.intro⟩

theorem hc554 : searchClosed 22 11 {47,71,127,191,283}=true := by decide +kernel

theorem hc555 : searchClosed 22 11 {47,71,127,191,283,1151}=true := by decide +kernel

theorem hc556 : searchClosed 22 11 {47,71,127,191,283,1523}=true := by decide +kernel

theorem hc557 : searchClosed 22 11 {47,71,127,191,283,1697}=true := by decide +kernel

theorem hc558 : searchClosed 22 11 {47,71,127,191,283,1523,1697}=true := by decide +kernel

theorem hc559 : searchClosed 23 10 {47,71,127,191,283}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,283}) [{47,71,127,191,283},{47,71,127,191,283,1151},{47,71,127,191,283,1523},{47,71,127,191,283,1697},{47,71,127,191,283,1523,1697}] (by decide +kernel) ⟨hc554,hc555,hc556,hc557,hc558,True.intro⟩

theorem hc560 : searchClosed 22 11 {47,71,127,191,283,563}=true := by decide +kernel

theorem hc561 : searchClosed 22 11 {47,71,127,191,283,563,1523}=true := by decide +kernel

theorem hc562 : searchClosed 22 11 {47,71,127,191,283,563,1697}=true := by decide +kernel

theorem hc563 : searchClosed 23 10 {47,71,127,191,283,563}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,283,563}) [{47,71,127,191,283,563},{47,71,127,191,283,563,1523},{47,71,127,191,283,563,1697}] (by decide +kernel) ⟨hc560,hc561,hc562,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
