import SeedBudget.SevenTableParts.Part0039

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc852 : searchClosed 50 11 {47,71,127,283,383,563,761,1531}=true := by decide +kernel

theorem hc853 : searchClosed 50 11 {47,71,127,283,383,563,761,1697}=true := by decide +kernel

theorem hc854 : searchClosed 50 11 {47,71,127,283,383,563,761,1531,1697}=true := by decide +kernel

theorem hc855 : searchClosed 51 10 {47,71,127,283,383,563,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383,563,761}) [{47,71,127,283,383,563,761},{47,71,127,283,383,563,761,1531},{47,71,127,283,383,563,761,1697},{47,71,127,283,383,563,761,1531,1697}] (by decide +kernel) ⟨hc851,hc852,hc853,hc854,True.intro⟩

theorem hc856 : searchClosed 50 11 {47,71,127,283,383,751,761}=true := by decide +kernel

theorem hc857 : searchClosed 50 11 {47,71,127,283,383,751,761,1151}=true := by decide +kernel

theorem hc858 : searchClosed 50 11 {47,71,127,283,383,751,761,1531}=true := by decide +kernel

theorem hc859 : searchClosed 50 11 {47,71,127,283,383,751,761,1697}=true := by decide +kernel

theorem hc860 : searchClosed 50 11 {47,71,127,283,383,751,761,1151,1531}=true := by decide +kernel

theorem hc861 : searchClosed 50 11 {47,71,127,283,383,751,761,1531,1697}=true := by decide +kernel

theorem hc862 : searchClosed 51 10 {47,71,127,283,383,751,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383,751,761}) [{47,71,127,283,383,751,761},{47,71,127,283,383,751,761,1151},{47,71,127,283,383,751,761,1531},{47,71,127,283,383,751,761,1697},{47,71,127,283,383,751,761,1151,1531},{47,71,127,283,383,751,761,1531,1697}] (by decide +kernel) ⟨hc856,hc857,hc858,hc859,hc860,hc861,True.intro⟩

theorem hc863 : searchClosed 51 10 {47,71,127,283,383,751,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
