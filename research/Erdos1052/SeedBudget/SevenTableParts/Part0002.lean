import SeedBudget.SevenTableParts.Part0001

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc48 : searchClosed 51 10 {127,191,383,761}=true := by decide +kernel

theorem hc49 : searchClosed 51 10 {127,191,383,863}=true := by decide +kernel

theorem hc50 : searchClosed 51 10 {127,191,383,971}=true := by decide +kernel

theorem hc51 : searchClosed 51 10 {127,191,383,647,761}=true := by decide +kernel

theorem hc52 : searchClosed 51 10 {127,191,383,761,863}=true := by decide +kernel

theorem hc53 : searchClosed 52 9 {127,191,383}=true := close_split (k:=51) (L:=9) (P:={127,191,383}) [{127,191,383},{127,191,383,647},{127,191,383,761},{127,191,383,863},{127,191,383,971},{127,191,383,647,761},{127,191,383,761,863}] (by decide +kernel) ⟨hc46,hc47,hc48,hc49,hc50,hc51,hc52,True.intro⟩

theorem hc54 : searchClosed 52 9 {127,191,431}=true := by decide +kernel

theorem hc55 : searchClosed 52 9 {127,191,383,431}=true := by decide +kernel

theorem hc56 : searchClosed 53 8 {127,191}=true := close_split (k:=52) (L:=8) (P:={127,191}) [{127,191},{127,191,383},{127,191,431},{127,191,383,431}] (by decide +kernel) ⟨hc45,hc53,hc54,hc55,True.intro⟩

theorem hc57 : searchClosed 54 7 {127}=true := close_split (k:=53) (L:=7) (P:={127}) [{127},{127,191}] (by decide +kernel) ⟨hc36,hc56,True.intro⟩

theorem hc58 : searchClosed 52 9 {71,107}=true := by decide +kernel

theorem hc59 : searchClosed 52 9 {71,107,283}=true := by decide +kernel

theorem hc60 : searchClosed 52 9 {71,107,383}=true := by decide +kernel

theorem hc61 : searchClosed 52 9 {71,107,283,383}=true := by decide +kernel

theorem hc62 : searchClosed 53 8 {71,107}=true := close_split (k:=52) (L:=8) (P:={71,107}) [{71,107},{71,107,283},{71,107,383},{71,107,283,383}] (by decide +kernel) ⟨hc58,hc59,hc60,hc61,True.intro⟩

theorem hc63 : searchClosed 52 9 {71,107,191}=true := by decide +kernel

theorem hc64 : searchClosed 52 9 {71,107,191,283}=true := by decide +kernel

theorem hc65 : searchClosed 52 9 {71,107,191,383}=true := by decide +kernel

theorem hc66 : searchClosed 52 9 {71,107,191,283,383}=true := by decide +kernel

theorem hc67 : searchClosed 53 8 {71,107,191}=true := close_split (k:=52) (L:=8) (P:={71,107,191}) [{71,107,191},{71,107,191,283},{71,107,191,383},{71,107,191,283,383}] (by decide +kernel) ⟨hc63,hc64,hc65,hc66,True.intro⟩

theorem hc68 : searchClosed 54 7 {71,107}=true := close_split (k:=53) (L:=7) (P:={71,107}) [{71,107},{71,107,191}] (by decide +kernel) ⟨hc62,hc67,True.intro⟩

theorem hc69 : searchClosed 51 10 {71,127}=true := by decide +kernel

theorem hc70 : searchClosed 51 10 {71,127,647}=true := by decide +kernel

theorem hc71 : searchClosed 51 10 {71,127,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
