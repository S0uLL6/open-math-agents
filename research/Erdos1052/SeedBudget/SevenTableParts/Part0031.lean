import SeedBudget.SevenTableParts.Part0030

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc672 : searchClosed 50 11 {47,71,127,283,1523}=true := by decide +kernel

theorem hc673 : searchClosed 50 11 {47,71,127,283,1697}=true := by decide +kernel

theorem hc674 : searchClosed 50 11 {47,71,127,283,1151,1523}=true := by decide +kernel

theorem hc675 : searchClosed 50 11 {47,71,127,283,1151,1697}=true := by decide +kernel

theorem hc676 : searchClosed 50 11 {47,71,127,283,1523,1697}=true := by decide +kernel

theorem hc677 : searchClosed 50 11 {47,71,127,283,1151,1523,1697}=true := by decide +kernel

theorem hc678 : searchClosed 51 10 {47,71,127,283}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283}) [{47,71,127,283},{47,71,127,283,1151},{47,71,127,283,1523},{47,71,127,283,1697},{47,71,127,283,1151,1523},{47,71,127,283,1151,1697},{47,71,127,283,1523,1697},{47,71,127,283,1151,1523,1697}] (by decide +kernel) ⟨hc670,hc671,hc672,hc673,hc674,hc675,hc676,hc677,True.intro⟩

theorem hc679 : searchClosed 50 11 {47,71,127,283,563}=true := by decide +kernel

theorem hc680 : searchClosed 50 11 {47,71,127,283,563,1151}=true := by decide +kernel

theorem hc681 : searchClosed 50 11 {47,71,127,283,563,1523}=true := by decide +kernel

theorem hc682 : searchClosed 50 11 {47,71,127,283,563,1697}=true := by decide +kernel

theorem hc683 : searchClosed 50 11 {47,71,127,283,563,1151,1523}=true := by decide +kernel

theorem hc684 : searchClosed 50 11 {47,71,127,283,563,1151,1697}=true := by decide +kernel

theorem hc685 : searchClosed 50 11 {47,71,127,283,563,1523,1697}=true := by decide +kernel

theorem hc686 : searchClosed 51 10 {47,71,127,283,563}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,563}) [{47,71,127,283,563},{47,71,127,283,563,1151},{47,71,127,283,563,1523},{47,71,127,283,563,1697},{47,71,127,283,563,1151,1523},{47,71,127,283,563,1151,1697},{47,71,127,283,563,1523,1697}] (by decide +kernel) ⟨hc679,hc680,hc681,hc682,hc683,hc684,hc685,True.intro⟩

theorem hc687 : searchClosed 51 10 {47,71,127,283,647}=true := by decide +kernel

theorem hc688 : searchClosed 50 11 {47,71,127,283,751}=true := by decide +kernel

theorem hc689 : searchClosed 50 11 {47,71,127,283,751,1151}=true := by decide +kernel

theorem hc690 : searchClosed 50 11 {47,71,127,283,751,1523}=true := by decide +kernel

theorem hc691 : searchClosed 50 11 {47,71,127,283,751,1697}=true := by decide +kernel

theorem hc692 : searchClosed 50 11 {47,71,127,283,751,1151,1523}=true := by decide +kernel

theorem hc693 : searchClosed 50 11 {47,71,127,283,751,1151,1697}=true := by decide +kernel

theorem hc694 : searchClosed 50 11 {47,71,127,283,751,1523,1697}=true := by decide +kernel

theorem hc695 : searchClosed 50 11 {47,71,127,283,751,1151,1523,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
