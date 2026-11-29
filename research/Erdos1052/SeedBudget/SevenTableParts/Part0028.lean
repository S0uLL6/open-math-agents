import SeedBudget.SevenTableParts.Part0027

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc600 : searchClosed 52 9 {47,127,191,281,383,431}=true := close_split (k:=51) (L:=9) (P:={47,127,191,281,383,431}) [{47,127,191,281,383,431}] (by decide +kernel) ⟨hc599,True.intro⟩

theorem hc601 : searchClosed 53 8 {47,127,191}=true := close_split (k:=52) (L:=8) (P:={47,127,191}) [{47,127,191},{47,127,191,281},{47,127,191,383},{47,127,191,431},{47,127,191,281,383},{47,127,191,281,431},{47,127,191,383,431},{47,127,191,281,383,431}] (by decide +kernel) ⟨hc487,hc493,hc522,hc529,hc557,hc568,hc590,hc600,True.intro⟩

theorem hc602 : searchClosed 54 7 {47,127}=true := close_split (k:=53) (L:=7) (P:={47,127}) [{47,127},{47,127,191}] (by decide +kernel) ⟨hc467,hc601,True.intro⟩

theorem hc603 : searchClosed 51 10 {47,71,107}=true := by decide +kernel

theorem hc604 : searchClosed 51 10 {47,71,107,563}=true := by decide +kernel

theorem hc605 : searchClosed 51 10 {47,71,107,641}=true := by decide +kernel

theorem hc606 : searchClosed 51 10 {47,71,107,751}=true := by decide +kernel

theorem hc607 : searchClosed 51 10 {47,71,107,641,751}=true := by decide +kernel

theorem hc608 : searchClosed 52 9 {47,71,107}=true := close_split (k:=51) (L:=9) (P:={47,71,107}) [{47,71,107},{47,71,107,563},{47,71,107,641},{47,71,107,751},{47,71,107,641,751}] (by decide +kernel) ⟨hc603,hc604,hc605,hc606,hc607,True.intro⟩

theorem hc609 : searchClosed 52 9 {47,71,107,281}=true := by decide +kernel

theorem hc610 : searchClosed 51 10 {47,71,107,283}=true := by decide +kernel

theorem hc611 : searchClosed 51 10 {47,71,107,283,563}=true := by decide +kernel

theorem hc612 : searchClosed 51 10 {47,71,107,283,641}=true := by decide +kernel

theorem hc613 : searchClosed 51 10 {47,71,107,283,751}=true := by decide +kernel

theorem hc614 : searchClosed 51 10 {47,71,107,283,641,751}=true := by decide +kernel

theorem hc615 : searchClosed 52 9 {47,71,107,283}=true := close_split (k:=51) (L:=9) (P:={47,71,107,283}) [{47,71,107,283},{47,71,107,283,563},{47,71,107,283,641},{47,71,107,283,751},{47,71,107,283,641,751}] (by decide +kernel) ⟨hc610,hc611,hc612,hc613,hc614,True.intro⟩

theorem hc616 : searchClosed 52 9 {47,71,107,383}=true := by decide +kernel

theorem hc617 : searchClosed 52 9 {47,71,107,281,283}=true := by decide +kernel

theorem hc618 : searchClosed 51 10 {47,71,107,283,383}=true := by decide +kernel

theorem hc619 : searchClosed 51 10 {47,71,107,283,383,751}=true := by decide +kernel

theorem hc620 : searchClosed 52 9 {47,71,107,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,107,283,383}) [{47,71,107,283,383},{47,71,107,283,383,751}] (by decide +kernel) ⟨hc618,hc619,True.intro⟩

theorem hc621 : searchClosed 53 8 {47,71,107}=true := close_split (k:=52) (L:=8) (P:={47,71,107}) [{47,71,107},{47,71,107,281},{47,71,107,283},{47,71,107,383},{47,71,107,281,283},{47,71,107,283,383}] (by decide +kernel) ⟨hc608,hc609,hc615,hc616,hc617,hc620,True.intro⟩

theorem hc622 : searchClosed 52 9 {47,71,107,191}=true := by decide +kernel

theorem hc623 : searchClosed 52 9 {47,71,107,191,283}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
