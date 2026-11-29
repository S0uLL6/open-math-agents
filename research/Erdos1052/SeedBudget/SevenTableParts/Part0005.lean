import SeedBudget.SevenTableParts.Part0004

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc96 : searchClosed 52 9 {71,127,191,283,383}=true := by decide +kernel

theorem hc97 : searchClosed 52 9 {71,127,191,283,431}=true := by decide +kernel

theorem hc98 : searchClosed 52 9 {71,127,191,383,431}=true := by decide +kernel

theorem hc99 : searchClosed 52 9 {71,127,191,283,383,431}=true := by decide +kernel

theorem hc100 : searchClosed 53 8 {71,127,191}=true := close_split (k:=52) (L:=8) (P:={71,127,191}) [{71,127,191},{71,127,191,283},{71,127,191,383},{71,127,191,431},{71,127,191,283,383},{71,127,191,283,431},{71,127,191,383,431},{71,127,191,283,383,431}] (by decide +kernel) ⟨hc92,hc93,hc94,hc95,hc96,hc97,hc98,hc99,True.intro⟩

theorem hc101 : searchClosed 54 7 {71,127}=true := close_split (k:=53) (L:=7) (P:={71,127}) [{71,127},{71,127,191}] (by decide +kernel) ⟨hc91,hc100,True.intro⟩

theorem hc102 : searchClosed 51 10 {107,127}=true := by decide +kernel

theorem hc103 : searchClosed 51 10 {107,127,641}=true := by decide +kernel

theorem hc104 : searchClosed 51 10 {107,127,647}=true := by decide +kernel

theorem hc105 : searchClosed 51 10 {107,127,761}=true := by decide +kernel

theorem hc106 : searchClosed 51 10 {107,127,863}=true := by decide +kernel

theorem hc107 : searchClosed 51 10 {107,127,641,761}=true := by decide +kernel

theorem hc108 : searchClosed 51 10 {107,127,641,863}=true := by decide +kernel

theorem hc109 : searchClosed 51 10 {107,127,761,863}=true := by decide +kernel

theorem hc110 : searchClosed 52 9 {107,127}=true := close_split (k:=51) (L:=9) (P:={107,127}) [{107,127},{107,127,641},{107,127,647},{107,127,761},{107,127,863},{107,127,641,761},{107,127,641,863},{107,127,761,863}] (by decide +kernel) ⟨hc102,hc103,hc104,hc105,hc106,hc107,hc108,hc109,True.intro⟩

theorem hc111 : searchClosed 52 9 {107,127,383}=true := by decide +kernel

theorem hc112 : searchClosed 52 9 {107,127,431}=true := by decide +kernel

theorem hc113 : searchClosed 52 9 {107,127,383,431}=true := by decide +kernel

theorem hc114 : searchClosed 53 8 {107,127}=true := close_split (k:=52) (L:=8) (P:={107,127}) [{107,127},{107,127,383},{107,127,431},{107,127,383,431}] (by decide +kernel) ⟨hc110,hc111,hc112,hc113,True.intro⟩

theorem hc115 : searchClosed 52 9 {107,127,191}=true := by decide +kernel

theorem hc116 : searchClosed 52 9 {107,127,191,383}=true := by decide +kernel

theorem hc117 : searchClosed 52 9 {107,127,191,431}=true := by decide +kernel

theorem hc118 : searchClosed 53 8 {107,127,191}=true := close_split (k:=52) (L:=8) (P:={107,127,191}) [{107,127,191},{107,127,191,383},{107,127,191,431}] (by decide +kernel) ⟨hc115,hc116,hc117,True.intro⟩

theorem hc119 : searchClosed 54 7 {107,127}=true := close_split (k:=53) (L:=7) (P:={107,127}) [{107,127},{107,127,191}] (by decide +kernel) ⟨hc114,hc118,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
