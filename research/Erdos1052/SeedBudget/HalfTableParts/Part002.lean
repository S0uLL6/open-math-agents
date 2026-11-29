import SeedBudget.HalfTableParts.Part001

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc48 : searchClosed 25 8 {71,107,191}=true := by decide +kernel

theorem hc49 : searchClosed 26 7 {71,107}=true := close_split (k:=25) (L:=7) (P:={71,107}) [{71,107},{71,107,191}] (by decide +kernel) ⟨hc47,hc48,True.intro⟩

theorem hc50 : searchClosed 24 9 {71,127}=true := by decide +kernel

theorem hc51 : searchClosed 24 9 {71,127,283}=true := by decide +kernel

theorem hc52 : searchClosed 24 9 {71,127,383}=true := by decide +kernel

theorem hc53 : searchClosed 24 9 {71,127,431}=true := by decide +kernel

theorem hc54 : searchClosed 24 9 {71,127,283,383}=true := by decide +kernel

theorem hc55 : searchClosed 24 9 {71,127,283,431}=true := by decide +kernel

theorem hc56 : searchClosed 24 9 {71,127,383,431}=true := by decide +kernel

theorem hc57 : searchClosed 24 9 {71,127,283,383,431}=true := by decide +kernel

theorem hc58 : searchClosed 25 8 {71,127}=true := close_split (k:=24) (L:=8) (P:={71,127}) [{71,127},{71,127,283},{71,127,383},{71,127,431},{71,127,283,383},{71,127,283,431},{71,127,383,431},{71,127,283,383,431}] (by decide +kernel) ⟨hc50,hc51,hc52,hc53,hc54,hc55,hc56,hc57,True.intro⟩

theorem hc59 : searchClosed 24 9 {71,127,191}=true := by decide +kernel

theorem hc60 : searchClosed 24 9 {71,127,191,283}=true := by decide +kernel

theorem hc61 : searchClosed 24 9 {71,127,191,383}=true := by decide +kernel

theorem hc62 : searchClosed 24 9 {71,127,191,431}=true := by decide +kernel

theorem hc63 : searchClosed 24 9 {71,127,191,283,383}=true := by decide +kernel

theorem hc64 : searchClosed 24 9 {71,127,191,283,431}=true := by decide +kernel

theorem hc65 : searchClosed 25 8 {71,127,191}=true := close_split (k:=24) (L:=8) (P:={71,127,191}) [{71,127,191},{71,127,191,283},{71,127,191,383},{71,127,191,431},{71,127,191,283,383},{71,127,191,283,431}] (by decide +kernel) ⟨hc59,hc60,hc61,hc62,hc63,hc64,True.intro⟩

theorem hc66 : searchClosed 26 7 {71,127}=true := close_split (k:=25) (L:=7) (P:={71,127}) [{71,127},{71,127,191}] (by decide +kernel) ⟨hc58,hc65,True.intro⟩

theorem hc67 : searchClosed 24 9 {107,127}=true := by decide +kernel

theorem hc68 : searchClosed 24 9 {107,127,383}=true := by decide +kernel

theorem hc69 : searchClosed 24 9 {107,127,431}=true := by decide +kernel

theorem hc70 : searchClosed 25 8 {107,127}=true := close_split (k:=24) (L:=8) (P:={107,127}) [{107,127},{107,127,383},{107,127,431}] (by decide +kernel) ⟨hc67,hc68,hc69,True.intro⟩

theorem hc71 : searchClosed 24 9 {107,127,191}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
