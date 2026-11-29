import SeedBudget.HalfTableParts.Part034

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc672 : searchClosed 22 11 {47,107,127,383,751,1283,1531}=true := by decide +kernel

theorem hc673 : searchClosed 22 11 {47,107,127,383,751,1523,1531}=true := by decide +kernel

theorem hc674 : searchClosed 23 10 {47,107,127,383,751}=true := close_split (k:=22) (L:=10) (P:={47,107,127,383,751}) [{47,107,127,383,751},{47,107,127,383,751,1283},{47,107,127,383,751,1523},{47,107,127,383,751,1531},{47,107,127,383,751,1283,1531},{47,107,127,383,751,1523,1531}] (by decide +kernel) ⟨hc668,hc669,hc670,hc671,hc672,hc673,True.intro⟩

theorem hc675 : searchClosed 23 10 {47,107,127,383,761}=true := by decide +kernel

theorem hc676 : searchClosed 23 10 {47,107,127,383,641,751}=true := by decide +kernel

theorem hc677 : searchClosed 23 10 {47,107,127,383,751,761}=true := by decide +kernel

theorem hc678 : searchClosed 24 9 {47,107,127,383}=true := close_split (k:=23) (L:=9) (P:={47,107,127,383}) [{47,107,127,383},{47,107,127,383,563},{47,107,127,383,641},{47,107,127,383,751},{47,107,127,383,761},{47,107,127,383,641,751},{47,107,127,383,751,761}] (by decide +kernel) ⟨hc665,hc666,hc667,hc674,hc675,hc676,hc677,True.intro⟩

theorem hc679 : searchClosed 24 9 {47,107,127,281,383}=true := by decide +kernel

theorem hc680 : searchClosed 25 8 {47,107,127}=true := close_split (k:=24) (L:=8) (P:={47,107,127}) [{47,107,127},{47,107,127,281},{47,107,127,383},{47,107,127,281,383}] (by decide +kernel) ⟨hc648,hc658,hc678,hc679,True.intro⟩

theorem hc681 : searchClosed 23 10 {47,107,127,191}=true := by decide +kernel

theorem hc682 : searchClosed 23 10 {47,107,127,191,563}=true := by decide +kernel

theorem hc683 : searchClosed 23 10 {47,107,127,191,641}=true := by decide +kernel

theorem hc684 : searchClosed 23 10 {47,107,127,191,751}=true := by decide +kernel

theorem hc685 : searchClosed 23 10 {47,107,127,191,761}=true := by decide +kernel

theorem hc686 : searchClosed 23 10 {47,107,127,191,641,751}=true := by decide +kernel

theorem hc687 : searchClosed 23 10 {47,107,127,191,751,761}=true := by decide +kernel

theorem hc688 : searchClosed 24 9 {47,107,127,191}=true := close_split (k:=23) (L:=9) (P:={47,107,127,191}) [{47,107,127,191},{47,107,127,191,563},{47,107,127,191,641},{47,107,127,191,751},{47,107,127,191,761},{47,107,127,191,641,751},{47,107,127,191,751,761}] (by decide +kernel) ⟨hc681,hc682,hc683,hc684,hc685,hc686,hc687,True.intro⟩

theorem hc689 : searchClosed 24 9 {47,107,127,191,281}=true := by decide +kernel

theorem hc690 : searchClosed 23 10 {47,107,127,191,383}=true := by decide +kernel

theorem hc691 : searchClosed 23 10 {47,107,127,191,383,751}=true := by decide +kernel

theorem hc692 : searchClosed 24 9 {47,107,127,191,383}=true := close_split (k:=23) (L:=9) (P:={47,107,127,191,383}) [{47,107,127,191,383},{47,107,127,191,383,751}] (by decide +kernel) ⟨hc690,hc691,True.intro⟩

theorem hc693 : searchClosed 25 8 {47,107,127,191}=true := close_split (k:=24) (L:=8) (P:={47,107,127,191}) [{47,107,127,191},{47,107,127,191,281},{47,107,127,191,383}] (by decide +kernel) ⟨hc688,hc689,hc692,True.intro⟩

theorem hc694 : searchClosed 26 7 {47,107,127}=true := close_split (k:=25) (L:=7) (P:={47,107,127}) [{47,107,127},{47,107,127,191}] (by decide +kernel) ⟨hc680,hc693,True.intro⟩

theorem hc695 : searchClosed 23 10 {47,71,107,127}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
