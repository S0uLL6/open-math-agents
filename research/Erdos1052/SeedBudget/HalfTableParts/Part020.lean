import SeedBudget.HalfTableParts.Part019

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc480 : searchClosed 22 11 {47,71,127,283,383,1523,1531}=true := by decide +kernel

theorem hc481 : searchClosed 22 11 {47,71,127,283,383,1523,1697}=true := by decide +kernel

theorem hc482 : searchClosed 22 11 {47,71,127,283,383,1531,1697}=true := by decide +kernel

theorem hc483 : searchClosed 22 11 {47,71,127,283,383,1523,1531,1697}=true := by decide +kernel

theorem hc484 : searchClosed 23 10 {47,71,127,283,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283,383}) [{47,71,127,283,383},{47,71,127,283,383,1151},{47,71,127,283,383,1523},{47,71,127,283,383,1531},{47,71,127,283,383,1697},{47,71,127,283,383,1151,1531},{47,71,127,283,383,1523,1531},{47,71,127,283,383,1523,1697},{47,71,127,283,383,1531,1697},{47,71,127,283,383,1523,1531,1697}] (by decide +kernel) ⟨hc474,hc475,hc476,hc477,hc478,hc479,hc480,hc481,hc482,hc483,True.intro⟩

theorem hc485 : searchClosed 22 11 {47,71,127,283,383,563}=true := by decide +kernel

theorem hc486 : searchClosed 22 11 {47,71,127,283,383,563,1523}=true := by decide +kernel

theorem hc487 : searchClosed 22 11 {47,71,127,283,383,563,1531}=true := by decide +kernel

theorem hc488 : searchClosed 22 11 {47,71,127,283,383,563,1697}=true := by decide +kernel

theorem hc489 : searchClosed 22 11 {47,71,127,283,383,563,1523,1531}=true := by decide +kernel

theorem hc490 : searchClosed 22 11 {47,71,127,283,383,563,1531,1697}=true := by decide +kernel

theorem hc491 : searchClosed 23 10 {47,71,127,283,383,563}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283,383,563}) [{47,71,127,283,383,563},{47,71,127,283,383,563,1523},{47,71,127,283,383,563,1531},{47,71,127,283,383,563,1697},{47,71,127,283,383,563,1523,1531},{47,71,127,283,383,563,1531,1697}] (by decide +kernel) ⟨hc485,hc486,hc487,hc488,hc489,hc490,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
