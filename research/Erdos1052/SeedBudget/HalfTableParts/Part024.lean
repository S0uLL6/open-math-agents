import SeedBudget.HalfTableParts.Part023

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc528 : searchClosed 22 11 {47,71,127,281,283,383,1523,1531}=true := by decide +kernel

theorem hc529 : searchClosed 22 11 {47,71,127,281,283,383,1531,1697}=true := by decide +kernel

theorem hc530 : searchClosed 22 11 {47,71,127,281,283,383,1123,1523,1531}=true := by decide +kernel

theorem hc531 : searchClosed 22 11 {47,71,127,281,283,383,1123,1531,1697}=true := by decide +kernel

theorem hc532 : searchClosed 23 10 {47,71,127,281,283,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,281,283,383}) [{47,71,127,281,283,383},{47,71,127,281,283,383,1123},{47,71,127,281,283,383,1523},{47,71,127,281,283,383,1531},{47,71,127,281,283,383,1697},{47,71,127,281,283,383,1123,1523},{47,71,127,281,283,383,1123,1531},{47,71,127,281,283,383,1123,1697},{47,71,127,281,283,383,1523,1531},{47,71,127,281,283,383,1531,1697},{47,71,127,281,283,383,1123,1523,1531},{47,71,127,281,283,383,1123,1531,1697}] (by decide +kernel) ⟨hc520,hc521,hc522,hc523,hc524,hc525,hc526,hc527,hc528,hc529,hc530,hc531,True.intro⟩

theorem hc533 : searchClosed 22 11 {47,71,127,281,283,383,761}=true := by decide +kernel

theorem hc534 : searchClosed 22 11 {47,71,127,281,283,383,761,1123}=true := by decide +kernel

theorem hc535 : searchClosed 22 11 {47,71,127,281,283,383,761,1531}=true := by decide +kernel

theorem hc536 : searchClosed 22 11 {47,71,127,281,283,383,761,1123,1531}=true := by decide +kernel

theorem hc537 : searchClosed 23 10 {47,71,127,281,283,383,761}=true := close_split (k:=22) (L:=10) (P:={47,71,127,281,283,383,761}) [{47,71,127,281,283,383,761},{47,71,127,281,283,383,761,1123},{47,71,127,281,283,383,761,1531},{47,71,127,281,283,383,761,1123,1531}] (by decide +kernel) ⟨hc533,hc534,hc535,hc536,True.intro⟩

theorem hc538 : searchClosed 24 9 {47,71,127,281,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,281,283,383}) [{47,71,127,281,283,383},{47,71,127,281,283,383,761}] (by decide +kernel) ⟨hc532,hc537,True.intro⟩

theorem hc539 : searchClosed 25 8 {47,71,127}=true := close_split (k:=24) (L:=8) (P:={47,71,127}) [{47,71,127},{47,71,127,281},{47,71,127,283},{47,71,127,383},{47,71,127,431},{47,71,127,281,283},{47,71,127,281,383},{47,71,127,283,383},{47,71,127,283,431},{47,71,127,281,283,383}] (by decide +kernel) ⟨hc381,hc392,hc415,hc438,hc441,hc458,hc473,hc516,hc519,hc538,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
