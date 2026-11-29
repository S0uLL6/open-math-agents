import SeedBudget.SevenTableParts.Part0000

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc24 : searchClosed 52 9 {107,431}=true := by decide +kernel

theorem hc25 : searchClosed 52 9 {107,383,431}=true := by decide +kernel

theorem hc26 : searchClosed 53 8 {107}=true := close_split (k:=52) (L:=8) (P:={107}) [{107},{107,383},{107,431},{107,383,431}] (by decide +kernel) ⟨hc22,hc23,hc24,hc25,True.intro⟩

theorem hc27 : searchClosed 52 9 {107,191}=true := by decide +kernel

theorem hc28 : searchClosed 52 9 {107,191,383}=true := by decide +kernel

theorem hc29 : searchClosed 52 9 {107,191,431}=true := by decide +kernel

theorem hc30 : searchClosed 53 8 {107,191}=true := close_split (k:=52) (L:=8) (P:={107,191}) [{107,191},{107,191,383},{107,191,431}] (by decide +kernel) ⟨hc27,hc28,hc29,True.intro⟩

theorem hc31 : searchClosed 54 7 {107}=true := close_split (k:=53) (L:=7) (P:={107}) [{107},{107,191}] (by decide +kernel) ⟨hc26,hc30,True.intro⟩

theorem hc32 : searchClosed 52 9 {127}=true := by decide +kernel

theorem hc33 : searchClosed 52 9 {127,383}=true := by decide +kernel

theorem hc34 : searchClosed 52 9 {127,431}=true := by decide +kernel

theorem hc35 : searchClosed 52 9 {127,383,431}=true := by decide +kernel

theorem hc36 : searchClosed 53 8 {127}=true := close_split (k:=52) (L:=8) (P:={127}) [{127},{127,383},{127,431},{127,383,431}] (by decide +kernel) ⟨hc32,hc33,hc34,hc35,True.intro⟩

theorem hc37 : searchClosed 51 10 {127,191}=true := by decide +kernel

theorem hc38 : searchClosed 51 10 {127,191,647}=true := by decide +kernel

theorem hc39 : searchClosed 51 10 {127,191,761}=true := by decide +kernel

theorem hc40 : searchClosed 51 10 {127,191,863}=true := by decide +kernel

theorem hc41 : searchClosed 51 10 {127,191,971}=true := by decide +kernel

theorem hc42 : searchClosed 51 10 {127,191,647,761}=true := by decide +kernel

theorem hc43 : searchClosed 51 10 {127,191,761,863}=true := by decide +kernel

theorem hc44 : searchClosed 51 10 {127,191,761,971}=true := by decide +kernel

theorem hc45 : searchClosed 52 9 {127,191}=true := close_split (k:=51) (L:=9) (P:={127,191}) [{127,191},{127,191,647},{127,191,761},{127,191,863},{127,191,971},{127,191,647,761},{127,191,761,863},{127,191,761,971}] (by decide +kernel) ⟨hc37,hc38,hc39,hc40,hc41,hc42,hc43,hc44,True.intro⟩

theorem hc46 : searchClosed 51 10 {127,191,383}=true := by decide +kernel

theorem hc47 : searchClosed 51 10 {127,191,383,647}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
