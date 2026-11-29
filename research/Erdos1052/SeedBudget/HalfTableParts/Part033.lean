import SeedBudget.HalfTableParts.Part032

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc636 : searchClosed 26 7 {47,71,127}=true := close_split (k:=25) (L:=7) (P:={47,71,127}) [{47,71,127},{47,71,127,191}] (by decide +kernel) ⟨hc539,hc635,True.intro⟩

theorem hc637 : searchClosed 23 10 {47,107,127}=true := by decide +kernel

theorem hc638 : searchClosed 23 10 {47,107,127,563}=true := by decide +kernel

theorem hc639 : searchClosed 23 10 {47,107,127,641}=true := by decide +kernel

theorem hc640 : searchClosed 23 10 {47,107,127,751}=true := by decide +kernel

theorem hc641 : searchClosed 23 10 {47,107,127,761}=true := by decide +kernel

theorem hc642 : searchClosed 23 10 {47,107,127,563,641}=true := by decide +kernel

theorem hc643 : searchClosed 23 10 {47,107,127,563,761}=true := by decide +kernel

theorem hc644 : searchClosed 23 10 {47,107,127,641,751}=true := by decide +kernel

theorem hc645 : searchClosed 23 10 {47,107,127,641,761}=true := by decide +kernel

theorem hc646 : searchClosed 23 10 {47,107,127,751,761}=true := by decide +kernel

theorem hc647 : searchClosed 23 10 {47,107,127,641,751,761}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
