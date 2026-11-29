import SeedBudget.HalfTableParts.Part002

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc72 : searchClosed 24 9 {107,127,191,383}=true := by decide +kernel

theorem hc73 : searchClosed 25 8 {107,127,191}=true := close_split (k:=24) (L:=8) (P:={107,127,191}) [{107,127,191},{107,127,191,383}] (by decide +kernel) ⟨hc71,hc72,True.intro⟩

theorem hc74 : searchClosed 26 7 {107,127}=true := close_split (k:=25) (L:=7) (P:={107,127}) [{107,127},{107,127,191}] (by decide +kernel) ⟨hc70,hc73,True.intro⟩

theorem hc75 : searchClosed 24 9 {71,107,127}=true := by decide +kernel

theorem hc76 : searchClosed 24 9 {71,107,127,283}=true := by decide +kernel

theorem hc77 : searchClosed 24 9 {71,107,127,383}=true := by decide +kernel

theorem hc78 : searchClosed 24 9 {71,107,127,283,383}=true := by decide +kernel

theorem hc79 : searchClosed 25 8 {71,107,127}=true := close_split (k:=24) (L:=8) (P:={71,107,127}) [{71,107,127},{71,107,127,283},{71,107,127,383},{71,107,127,283,383}] (by decide +kernel) ⟨hc75,hc76,hc77,hc78,True.intro⟩

theorem hc80 : searchClosed 25 8 {71,107,127,191}=true := by decide +kernel

theorem hc81 : searchClosed 26 7 {71,107,127}=true := close_split (k:=25) (L:=7) (P:={71,107,127}) [{71,107,127},{71,107,127,191}] (by decide +kernel) ⟨hc79,hc80,True.intro⟩

theorem hc82 : searchClosed 27 6 ∅=true := close_split (k:=26) (L:=6) (P:=∅) [∅,{71},{107},{127},{71,107},{71,127},{107,127},{71,107,127}] (by decide +kernel) ⟨hc2,hc19,hc24,hc42,hc49,hc66,hc74,hc81,True.intro⟩

theorem hc83 : searchClosed 23 10 {47}=true := by decide +kernel

theorem hc84 : searchClosed 23 10 {47,563}=true := by decide +kernel

theorem hc85 : searchClosed 23 10 {47,647}=true := by decide +kernel

theorem hc86 : searchClosed 23 10 {47,751}=true := by decide +kernel

theorem hc87 : searchClosed 23 10 {47,863}=true := by decide +kernel

theorem hc88 : searchClosed 23 10 {47,971}=true := by decide +kernel

theorem hc89 : searchClosed 23 10 {47,563,647}=true := by decide +kernel

theorem hc90 : searchClosed 23 10 {47,563,863}=true := by decide +kernel

theorem hc91 : searchClosed 23 10 {47,647,751}=true := by decide +kernel

theorem hc92 : searchClosed 23 10 {47,751,863}=true := by decide +kernel

theorem hc93 : searchClosed 23 10 {47,751,971}=true := by decide +kernel

theorem hc94 : searchClosed 24 9 {47}=true := close_split (k:=23) (L:=9) (P:={47}) [{47},{47,563},{47,647},{47,751},{47,863},{47,971},{47,563,647},{47,563,863},{47,647,751},{47,751,863},{47,751,971}] (by decide +kernel) ⟨hc83,hc84,hc85,hc86,hc87,hc88,hc89,hc90,hc91,hc92,hc93,True.intro⟩

theorem hc95 : searchClosed 24 9 {47,281}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
