import SeedBudget.HalfTableParts.Part018

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc456 : searchClosed 22 11 {47,71,127,281,283,761,1123,1697}=true := by decide +kernel

theorem hc457 : searchClosed 23 10 {47,71,127,281,283,761}=true := close_split (k:=22) (L:=10) (P:={47,71,127,281,283,761}) [{47,71,127,281,283,761},{47,71,127,281,283,761,1123},{47,71,127,281,283,761,1697},{47,71,127,281,283,761,1123,1697}] (by decide +kernel) ⟨hc453,hc454,hc455,hc456,True.intro⟩

theorem hc458 : searchClosed 24 9 {47,71,127,281,283}=true := close_split (k:=23) (L:=9) (P:={47,71,127,281,283}) [{47,71,127,281,283},{47,71,127,281,283,761}] (by decide +kernel) ⟨hc452,hc457,True.intro⟩

theorem hc459 : searchClosed 22 11 {47,71,127,281,383}=true := by decide +kernel

theorem hc460 : searchClosed 22 11 {47,71,127,281,383,1123}=true := by decide +kernel

theorem hc461 : searchClosed 22 11 {47,71,127,281,383,1523}=true := by decide +kernel

theorem hc462 : searchClosed 22 11 {47,71,127,281,383,1531}=true := by decide +kernel

theorem hc463 : searchClosed 22 11 {47,71,127,281,383,1123,1523}=true := by decide +kernel

theorem hc464 : searchClosed 22 11 {47,71,127,281,383,1123,1531}=true := by decide +kernel

theorem hc465 : searchClosed 22 11 {47,71,127,281,383,1523,1531}=true := by decide +kernel

theorem hc466 : searchClosed 22 11 {47,71,127,281,383,1123,1523,1531}=true := by decide +kernel

theorem hc467 : searchClosed 23 10 {47,71,127,281,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,281,383}) [{47,71,127,281,383},{47,71,127,281,383,1123},{47,71,127,281,383,1523},{47,71,127,281,383,1531},{47,71,127,281,383,1123,1523},{47,71,127,281,383,1123,1531},{47,71,127,281,383,1523,1531},{47,71,127,281,383,1123,1523,1531}] (by decide +kernel) ⟨hc459,hc460,hc461,hc462,hc463,hc464,hc465,hc466,True.intro⟩

theorem hc468 : searchClosed 22 11 {47,71,127,281,383,761}=true := by decide +kernel

theorem hc469 : searchClosed 22 11 {47,71,127,281,383,761,1123}=true := by decide +kernel

theorem hc470 : searchClosed 22 11 {47,71,127,281,383,761,1531}=true := by decide +kernel

theorem hc471 : searchClosed 22 11 {47,71,127,281,383,761,1123,1531}=true := by decide +kernel

theorem hc472 : searchClosed 23 10 {47,71,127,281,383,761}=true := close_split (k:=22) (L:=10) (P:={47,71,127,281,383,761}) [{47,71,127,281,383,761},{47,71,127,281,383,761,1123},{47,71,127,281,383,761,1531},{47,71,127,281,383,761,1123,1531}] (by decide +kernel) ⟨hc468,hc469,hc470,hc471,True.intro⟩

theorem hc473 : searchClosed 24 9 {47,71,127,281,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,281,383}) [{47,71,127,281,383},{47,71,127,281,383,761}] (by decide +kernel) ⟨hc467,hc472,True.intro⟩

theorem hc474 : searchClosed 22 11 {47,71,127,283,383}=true := by decide +kernel

theorem hc475 : searchClosed 22 11 {47,71,127,283,383,1151}=true := by decide +kernel

theorem hc476 : searchClosed 22 11 {47,71,127,283,383,1523}=true := by decide +kernel

theorem hc477 : searchClosed 22 11 {47,71,127,283,383,1531}=true := by decide +kernel

theorem hc478 : searchClosed 22 11 {47,71,127,283,383,1697}=true := by decide +kernel

theorem hc479 : searchClosed 22 11 {47,71,127,283,383,1151,1531}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
