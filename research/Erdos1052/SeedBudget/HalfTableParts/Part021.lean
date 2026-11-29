import SeedBudget.HalfTableParts.Part020

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc492 : searchClosed 22 11 {47,71,127,283,383,751}=true := by decide +kernel

theorem hc493 : searchClosed 22 11 {47,71,127,283,383,751,1151}=true := by decide +kernel

theorem hc494 : searchClosed 22 11 {47,71,127,283,383,751,1523}=true := by decide +kernel

theorem hc495 : searchClosed 22 11 {47,71,127,283,383,751,1531}=true := by decide +kernel

theorem hc496 : searchClosed 22 11 {47,71,127,283,383,751,1697}=true := by decide +kernel

theorem hc497 : searchClosed 22 11 {47,71,127,283,383,751,1151,1531}=true := by decide +kernel

theorem hc498 : searchClosed 22 11 {47,71,127,283,383,751,1523,1531}=true := by decide +kernel

theorem hc499 : searchClosed 22 11 {47,71,127,283,383,751,1523,1697}=true := by decide +kernel

theorem hc500 : searchClosed 22 11 {47,71,127,283,383,751,1531,1697}=true := by decide +kernel

theorem hc501 : searchClosed 22 11 {47,71,127,283,383,751,1523,1531,1697}=true := by decide +kernel

theorem hc502 : searchClosed 23 10 {47,71,127,283,383,751}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283,383,751}) [{47,71,127,283,383,751},{47,71,127,283,383,751,1151},{47,71,127,283,383,751,1523},{47,71,127,283,383,751,1531},{47,71,127,283,383,751,1697},{47,71,127,283,383,751,1151,1531},{47,71,127,283,383,751,1523,1531},{47,71,127,283,383,751,1523,1697},{47,71,127,283,383,751,1531,1697},{47,71,127,283,383,751,1523,1531,1697}] (by decide +kernel) ⟨hc492,hc493,hc494,hc495,hc496,hc497,hc498,hc499,hc500,hc501,True.intro⟩

theorem hc503 : searchClosed 22 11 {47,71,127,283,383,761}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
