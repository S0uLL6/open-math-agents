import SeedBudget.SevenTableParts.Part0031

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc696 : searchClosed 51 10 {47,71,127,283,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,751}) [{47,71,127,283,751},{47,71,127,283,751,1151},{47,71,127,283,751,1523},{47,71,127,283,751,1697},{47,71,127,283,751,1151,1523},{47,71,127,283,751,1151,1697},{47,71,127,283,751,1523,1697},{47,71,127,283,751,1151,1523,1697}] (by decide +kernel) ⟨hc688,hc689,hc690,hc691,hc692,hc693,hc694,hc695,True.intro⟩

theorem hc697 : searchClosed 51 10 {47,71,127,283,761}=true := by decide +kernel

theorem hc698 : searchClosed 51 10 {47,71,127,283,863}=true := by decide +kernel

theorem hc699 : searchClosed 51 10 {47,71,127,283,563,761}=true := by decide +kernel

theorem hc700 : searchClosed 51 10 {47,71,127,283,563,863}=true := by decide +kernel

theorem hc701 : searchClosed 51 10 {47,71,127,283,647,751}=true := by decide +kernel

theorem hc702 : searchClosed 51 10 {47,71,127,283,751,761}=true := by decide +kernel

theorem hc703 : searchClosed 51 10 {47,71,127,283,751,863}=true := by decide +kernel

theorem hc704 : searchClosed 51 10 {47,71,127,283,761,863}=true := by decide +kernel

theorem hc705 : searchClosed 51 10 {47,71,127,283,751,761,863}=true := by decide +kernel

theorem hc706 : searchClosed 52 9 {47,71,127,283}=true := close_split (k:=51) (L:=9) (P:={47,71,127,283}) [{47,71,127,283},{47,71,127,283,563},{47,71,127,283,647},{47,71,127,283,751},{47,71,127,283,761},{47,71,127,283,863},{47,71,127,283,563,761},{47,71,127,283,563,863},{47,71,127,283,647,751},{47,71,127,283,751,761},{47,71,127,283,751,863},{47,71,127,283,761,863},{47,71,127,283,751,761,863}] (by decide +kernel) ⟨hc678,hc686,hc687,hc696,hc697,hc698,hc699,hc700,hc701,hc702,hc703,hc704,hc705,True.intro⟩

theorem hc707 : searchClosed 50 11 {47,71,127,383}=true := by decide +kernel

theorem hc708 : searchClosed 50 11 {47,71,127,383,1151}=true := by decide +kernel

theorem hc709 : searchClosed 50 11 {47,71,127,383,1277}=true := by decide +kernel

theorem hc710 : searchClosed 50 11 {47,71,127,383,1523}=true := by decide +kernel

theorem hc711 : searchClosed 50 11 {47,71,127,383,1531}=true := by decide +kernel

theorem hc712 : searchClosed 50 11 {47,71,127,383,1151,1523}=true := by decide +kernel

theorem hc713 : searchClosed 50 11 {47,71,127,383,1151,1531}=true := by decide +kernel

theorem hc714 : searchClosed 50 11 {47,71,127,383,1277,1523}=true := by decide +kernel

theorem hc715 : searchClosed 50 11 {47,71,127,383,1277,1531}=true := by decide +kernel

theorem hc716 : searchClosed 50 11 {47,71,127,383,1523,1531}=true := by decide +kernel

theorem hc717 : searchClosed 50 11 {47,71,127,383,1151,1523,1531}=true := by decide +kernel

theorem hc718 : searchClosed 50 11 {47,71,127,383,1277,1523,1531}=true := by decide +kernel

theorem hc719 : searchClosed 51 10 {47,71,127,383}=true := close_split (k:=50) (L:=10) (P:={47,71,127,383}) [{47,71,127,383},{47,71,127,383,1151},{47,71,127,383,1277},{47,71,127,383,1523},{47,71,127,383,1531},{47,71,127,383,1151,1523},{47,71,127,383,1151,1531},{47,71,127,383,1277,1523},{47,71,127,383,1277,1531},{47,71,127,383,1523,1531},{47,71,127,383,1151,1523,1531},{47,71,127,383,1277,1523,1531}] (by decide +kernel) ⟨hc707,hc708,hc709,hc710,hc711,hc712,hc713,hc714,hc715,hc716,hc717,hc718,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
