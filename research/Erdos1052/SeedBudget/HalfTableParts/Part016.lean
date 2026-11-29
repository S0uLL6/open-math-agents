import SeedBudget.HalfTableParts.Part015

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc384 : searchClosed 22 11 {47,71,127,281,1151}=true := by decide +kernel

theorem hc385 : searchClosed 22 11 {47,71,127,281,1277}=true := by decide +kernel

theorem hc386 : searchClosed 22 11 {47,71,127,281,1523}=true := by decide +kernel

theorem hc387 : searchClosed 22 11 {47,71,127,281,1123,1151}=true := by decide +kernel

theorem hc388 : searchClosed 22 11 {47,71,127,281,1123,1277}=true := by decide +kernel

theorem hc389 : searchClosed 22 11 {47,71,127,281,1123,1523}=true := by decide +kernel

theorem hc390 : searchClosed 23 10 {47,71,127,281}=true := close_split (k:=22) (L:=10) (P:={47,71,127,281}) [{47,71,127,281},{47,71,127,281,1123},{47,71,127,281,1151},{47,71,127,281,1277},{47,71,127,281,1523},{47,71,127,281,1123,1151},{47,71,127,281,1123,1277},{47,71,127,281,1123,1523}] (by decide +kernel) ⟨hc382,hc383,hc384,hc385,hc386,hc387,hc388,hc389,True.intro⟩

theorem hc391 : searchClosed 23 10 {47,71,127,281,761}=true := by decide +kernel

theorem hc392 : searchClosed 24 9 {47,71,127,281}=true := close_split (k:=23) (L:=9) (P:={47,71,127,281}) [{47,71,127,281},{47,71,127,281,761}] (by decide +kernel) ⟨hc390,hc391,True.intro⟩

theorem hc393 : searchClosed 22 11 {47,71,127,283}=true := by decide +kernel

theorem hc394 : searchClosed 22 11 {47,71,127,283,1151}=true := by decide +kernel

theorem hc395 : searchClosed 22 11 {47,71,127,283,1523}=true := by decide +kernel

theorem hc396 : searchClosed 22 11 {47,71,127,283,1697}=true := by decide +kernel

theorem hc397 : searchClosed 22 11 {47,71,127,283,1151,1523}=true := by decide +kernel

theorem hc398 : searchClosed 22 11 {47,71,127,283,1151,1697}=true := by decide +kernel

theorem hc399 : searchClosed 22 11 {47,71,127,283,1523,1697}=true := by decide +kernel

theorem hc400 : searchClosed 23 10 {47,71,127,283}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283}) [{47,71,127,283},{47,71,127,283,1151},{47,71,127,283,1523},{47,71,127,283,1697},{47,71,127,283,1151,1523},{47,71,127,283,1151,1697},{47,71,127,283,1523,1697}] (by decide +kernel) ⟨hc393,hc394,hc395,hc396,hc397,hc398,hc399,True.intro⟩

theorem hc401 : searchClosed 23 10 {47,71,127,283,563}=true := by decide +kernel

theorem hc402 : searchClosed 22 11 {47,71,127,283,751}=true := by decide +kernel

theorem hc403 : searchClosed 22 11 {47,71,127,283,751,1151}=true := by decide +kernel

theorem hc404 : searchClosed 22 11 {47,71,127,283,751,1523}=true := by decide +kernel

theorem hc405 : searchClosed 22 11 {47,71,127,283,751,1697}=true := by decide +kernel

theorem hc406 : searchClosed 22 11 {47,71,127,283,751,1151,1523}=true := by decide +kernel

theorem hc407 : searchClosed 22 11 {47,71,127,283,751,1151,1697}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
