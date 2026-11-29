import SeedBudget.SevenTableParts.Part0005

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc120 : searchClosed 52 9 {71,107,127}=true := by decide +kernel

theorem hc121 : searchClosed 52 9 {71,107,127,283}=true := by decide +kernel

theorem hc122 : searchClosed 52 9 {71,107,127,383}=true := by decide +kernel

theorem hc123 : searchClosed 51 10 {71,107,127,283,383}=true := by decide +kernel

theorem hc124 : searchClosed 51 10 {71,107,127,283,383,641}=true := by decide +kernel

theorem hc125 : searchClosed 51 10 {71,107,127,283,383,761}=true := by decide +kernel

theorem hc126 : searchClosed 52 9 {71,107,127,283,383}=true := close_split (k:=51) (L:=9) (P:={71,107,127,283,383}) [{71,107,127,283,383},{71,107,127,283,383,641},{71,107,127,283,383,761}] (by decide +kernel) ⟨hc123,hc124,hc125,True.intro⟩

theorem hc127 : searchClosed 53 8 {71,107,127}=true := close_split (k:=52) (L:=8) (P:={71,107,127}) [{71,107,127},{71,107,127,283},{71,107,127,383},{71,107,127,283,383}] (by decide +kernel) ⟨hc120,hc121,hc122,hc126,True.intro⟩

theorem hc128 : searchClosed 52 9 {71,107,127,191}=true := by decide +kernel

theorem hc129 : searchClosed 51 10 {71,107,127,191,283}=true := by decide +kernel

theorem hc130 : searchClosed 51 10 {71,107,127,191,283,641}=true := by decide +kernel

theorem hc131 : searchClosed 51 10 {71,107,127,191,283,761}=true := by decide +kernel

theorem hc132 : searchClosed 52 9 {71,107,127,191,283}=true := close_split (k:=51) (L:=9) (P:={71,107,127,191,283}) [{71,107,127,191,283},{71,107,127,191,283,641},{71,107,127,191,283,761}] (by decide +kernel) ⟨hc129,hc130,hc131,True.intro⟩

theorem hc133 : searchClosed 52 9 {71,107,127,191,383}=true := by decide +kernel

theorem hc134 : searchClosed 52 9 {71,107,127,191,283,383}=true := by decide +kernel

theorem hc135 : searchClosed 53 8 {71,107,127,191}=true := close_split (k:=52) (L:=8) (P:={71,107,127,191}) [{71,107,127,191},{71,107,127,191,283},{71,107,127,191,383},{71,107,127,191,283,383}] (by decide +kernel) ⟨hc128,hc132,hc133,hc134,True.intro⟩

theorem hc136 : searchClosed 54 7 {71,107,127}=true := close_split (k:=53) (L:=7) (P:={71,107,127}) [{71,107,127},{71,107,127,191}] (by decide +kernel) ⟨hc127,hc135,True.intro⟩

theorem hc137 : searchClosed 55 6 ∅=true := close_split (k:=54) (L:=6) (P:=∅) [∅,{71},{107},{127},{71,107},{71,127},{107,127},{71,107,127}] (by decide +kernel) ⟨hc2,hc21,hc31,hc57,hc68,hc101,hc119,hc136,True.intro⟩

theorem hc138 : searchClosed 51 10 {47}=true := by decide +kernel

theorem hc139 : searchClosed 51 10 {47,563}=true := by decide +kernel

theorem hc140 : searchClosed 51 10 {47,647}=true := by decide +kernel

theorem hc141 : searchClosed 51 10 {47,751}=true := by decide +kernel

theorem hc142 : searchClosed 51 10 {47,863}=true := by decide +kernel

theorem hc143 : searchClosed 51 10 {47,971}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
