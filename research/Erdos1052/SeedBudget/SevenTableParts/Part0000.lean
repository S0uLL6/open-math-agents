import SeedBudget.SevenSearch

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc0 : searchClosed 53 8 ∅=true := by decide +kernel

theorem hc1 : searchClosed 53 8 {191}=true := by decide +kernel

theorem hc2 : searchClosed 54 7 ∅=true := close_split (k:=53) (L:=7) (P:=∅) [∅,{191}] (by decide +kernel) ⟨hc0,hc1,True.intro⟩

theorem hc3 : searchClosed 52 9 {71}=true := by decide +kernel

theorem hc4 : searchClosed 52 9 {71,283}=true := by decide +kernel

theorem hc5 : searchClosed 52 9 {71,383}=true := by decide +kernel

theorem hc6 : searchClosed 52 9 {71,431}=true := by decide +kernel

theorem hc7 : searchClosed 52 9 {71,283,383}=true := by decide +kernel

theorem hc8 : searchClosed 52 9 {71,283,431}=true := by decide +kernel

theorem hc9 : searchClosed 52 9 {71,383,431}=true := by decide +kernel

theorem hc10 : searchClosed 52 9 {71,283,383,431}=true := by decide +kernel

theorem hc11 : searchClosed 53 8 {71}=true := close_split (k:=52) (L:=8) (P:={71}) [{71},{71,283},{71,383},{71,431},{71,283,383},{71,283,431},{71,383,431},{71,283,383,431}] (by decide +kernel) ⟨hc3,hc4,hc5,hc6,hc7,hc8,hc9,hc10,True.intro⟩

theorem hc12 : searchClosed 52 9 {71,191}=true := by decide +kernel

theorem hc13 : searchClosed 52 9 {71,191,283}=true := by decide +kernel

theorem hc14 : searchClosed 52 9 {71,191,383}=true := by decide +kernel

theorem hc15 : searchClosed 52 9 {71,191,431}=true := by decide +kernel

theorem hc16 : searchClosed 52 9 {71,191,283,383}=true := by decide +kernel

theorem hc17 : searchClosed 52 9 {71,191,283,431}=true := by decide +kernel

theorem hc18 : searchClosed 52 9 {71,191,383,431}=true := by decide +kernel

theorem hc19 : searchClosed 52 9 {71,191,283,383,431}=true := by decide +kernel

theorem hc20 : searchClosed 53 8 {71,191}=true := close_split (k:=52) (L:=8) (P:={71,191}) [{71,191},{71,191,283},{71,191,383},{71,191,431},{71,191,283,383},{71,191,283,431},{71,191,383,431},{71,191,283,383,431}] (by decide +kernel) ⟨hc12,hc13,hc14,hc15,hc16,hc17,hc18,hc19,True.intro⟩

theorem hc21 : searchClosed 54 7 {71}=true := close_split (k:=53) (L:=7) (P:={71}) [{71},{71,191}] (by decide +kernel) ⟨hc11,hc20,True.intro⟩

theorem hc22 : searchClosed 52 9 {107}=true := by decide +kernel

theorem hc23 : searchClosed 52 9 {107,383}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
