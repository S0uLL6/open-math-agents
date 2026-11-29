import SeedBudget.HalfTableParts.Part021

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc504 : searchClosed 22 11 {47,71,127,283,383,761,1531}=true := by decide +kernel

theorem hc505 : searchClosed 22 11 {47,71,127,283,383,761,1697}=true := by decide +kernel

theorem hc506 : searchClosed 22 11 {47,71,127,283,383,761,1531,1697}=true := by decide +kernel

theorem hc507 : searchClosed 23 10 {47,71,127,283,383,761}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283,383,761}) [{47,71,127,283,383,761},{47,71,127,283,383,761,1531},{47,71,127,283,383,761,1697},{47,71,127,283,383,761,1531,1697}] (by decide +kernel) ⟨hc503,hc504,hc505,hc506,True.intro⟩

theorem hc508 : searchClosed 22 11 {47,71,127,283,383,563,761}=true := by decide +kernel

theorem hc509 : searchClosed 22 11 {47,71,127,283,383,563,761,1531}=true := by decide +kernel

theorem hc510 : searchClosed 23 10 {47,71,127,283,383,563,761}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283,383,563,761}) [{47,71,127,283,383,563,761},{47,71,127,283,383,563,761,1531}] (by decide +kernel) ⟨hc508,hc509,True.intro⟩

theorem hc511 : searchClosed 22 11 {47,71,127,283,383,751,761}=true := by decide +kernel

theorem hc512 : searchClosed 22 11 {47,71,127,283,383,751,761,1531}=true := by decide +kernel

theorem hc513 : searchClosed 22 11 {47,71,127,283,383,751,761,1697}=true := by decide +kernel

theorem hc514 : searchClosed 22 11 {47,71,127,283,383,751,761,1531,1697}=true := by decide +kernel

theorem hc515 : searchClosed 23 10 {47,71,127,283,383,751,761}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283,383,751,761}) [{47,71,127,283,383,751,761},{47,71,127,283,383,751,761,1531},{47,71,127,283,383,751,761,1697},{47,71,127,283,383,751,761,1531,1697}] (by decide +kernel) ⟨hc511,hc512,hc513,hc514,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
