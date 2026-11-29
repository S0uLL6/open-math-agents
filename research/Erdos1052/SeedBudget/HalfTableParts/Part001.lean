import SeedBudget.HalfTableParts.Part000

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc24 : searchClosed 26 7 {107}=true := close_split (k:=25) (L:=7) (P:={107}) [{107},{107,191}] (by decide +kernel) ⟨hc20,hc23,True.intro⟩

theorem hc25 : searchClosed 24 9 {127}=true := by decide +kernel

theorem hc26 : searchClosed 24 9 {127,383}=true := by decide +kernel

theorem hc27 : searchClosed 24 9 {127,431}=true := by decide +kernel

theorem hc28 : searchClosed 24 9 {127,383,431}=true := by decide +kernel

theorem hc29 : searchClosed 25 8 {127}=true := close_split (k:=24) (L:=8) (P:={127}) [{127},{127,383},{127,431},{127,383,431}] (by decide +kernel) ⟨hc25,hc26,hc27,hc28,True.intro⟩

theorem hc30 : searchClosed 23 10 {127,191}=true := by decide +kernel

theorem hc31 : searchClosed 23 10 {127,191,647}=true := by decide +kernel

theorem hc32 : searchClosed 23 10 {127,191,761}=true := by decide +kernel

theorem hc33 : searchClosed 23 10 {127,191,863}=true := by decide +kernel

theorem hc34 : searchClosed 23 10 {127,191,971}=true := by decide +kernel

theorem hc35 : searchClosed 23 10 {127,191,647,761}=true := by decide +kernel

theorem hc36 : searchClosed 23 10 {127,191,761,863}=true := by decide +kernel

theorem hc37 : searchClosed 24 9 {127,191}=true := close_split (k:=23) (L:=9) (P:={127,191}) [{127,191},{127,191,647},{127,191,761},{127,191,863},{127,191,971},{127,191,647,761},{127,191,761,863}] (by decide +kernel) ⟨hc30,hc31,hc32,hc33,hc34,hc35,hc36,True.intro⟩

theorem hc38 : searchClosed 24 9 {127,191,383}=true := by decide +kernel

theorem hc39 : searchClosed 24 9 {127,191,431}=true := by decide +kernel

theorem hc40 : searchClosed 24 9 {127,191,383,431}=true := by decide +kernel

theorem hc41 : searchClosed 25 8 {127,191}=true := close_split (k:=24) (L:=8) (P:={127,191}) [{127,191},{127,191,383},{127,191,431},{127,191,383,431}] (by decide +kernel) ⟨hc37,hc38,hc39,hc40,True.intro⟩

theorem hc42 : searchClosed 26 7 {127}=true := close_split (k:=25) (L:=7) (P:={127}) [{127},{127,191}] (by decide +kernel) ⟨hc29,hc41,True.intro⟩

theorem hc43 : searchClosed 24 9 {71,107}=true := by decide +kernel

theorem hc44 : searchClosed 24 9 {71,107,283}=true := by decide +kernel

theorem hc45 : searchClosed 24 9 {71,107,383}=true := by decide +kernel

theorem hc46 : searchClosed 24 9 {71,107,283,383}=true := by decide +kernel

theorem hc47 : searchClosed 25 8 {71,107}=true := close_split (k:=24) (L:=8) (P:={71,107}) [{71,107},{71,107,283},{71,107,383},{71,107,283,383}] (by decide +kernel) ⟨hc43,hc44,hc45,hc46,True.intro⟩

end HalfForest
end Erdos1052SeedBudget
