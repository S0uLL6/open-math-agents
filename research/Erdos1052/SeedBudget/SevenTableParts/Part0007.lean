import SeedBudget.SevenTableParts.Part0006

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc144 : searchClosed 51 10 {47,563,647}=true := by decide +kernel

theorem hc145 : searchClosed 51 10 {47,563,863}=true := by decide +kernel

theorem hc146 : searchClosed 51 10 {47,563,971}=true := by decide +kernel

theorem hc147 : searchClosed 51 10 {47,647,751}=true := by decide +kernel

theorem hc148 : searchClosed 51 10 {47,751,863}=true := by decide +kernel

theorem hc149 : searchClosed 51 10 {47,751,971}=true := by decide +kernel

theorem hc150 : searchClosed 52 9 {47}=true := close_split (k:=51) (L:=9) (P:={47}) [{47},{47,563},{47,647},{47,751},{47,863},{47,971},{47,563,647},{47,563,863},{47,563,971},{47,647,751},{47,751,863},{47,751,971}] (by decide +kernel) ⟨hc138,hc139,hc140,hc141,hc142,hc143,hc144,hc145,hc146,hc147,hc148,hc149,True.intro⟩

theorem hc151 : searchClosed 52 9 {47,281}=true := by decide +kernel

theorem hc152 : searchClosed 51 10 {47,383}=true := by decide +kernel

theorem hc153 : searchClosed 51 10 {47,383,563}=true := by decide +kernel

theorem hc154 : searchClosed 51 10 {47,383,647}=true := by decide +kernel

theorem hc155 : searchClosed 51 10 {47,383,751}=true := by decide +kernel

theorem hc156 : searchClosed 51 10 {47,383,863}=true := by decide +kernel

theorem hc157 : searchClosed 51 10 {47,383,971}=true := by decide +kernel

theorem hc158 : searchClosed 51 10 {47,383,563,647}=true := by decide +kernel

theorem hc159 : searchClosed 51 10 {47,383,563,863}=true := by decide +kernel

theorem hc160 : searchClosed 51 10 {47,383,647,751}=true := by decide +kernel

theorem hc161 : searchClosed 51 10 {47,383,751,863}=true := by decide +kernel

theorem hc162 : searchClosed 51 10 {47,383,751,971}=true := by decide +kernel

theorem hc163 : searchClosed 52 9 {47,383}=true := close_split (k:=51) (L:=9) (P:={47,383}) [{47,383},{47,383,563},{47,383,647},{47,383,751},{47,383,863},{47,383,971},{47,383,563,647},{47,383,563,863},{47,383,647,751},{47,383,751,863},{47,383,751,971}] (by decide +kernel) ⟨hc152,hc153,hc154,hc155,hc156,hc157,hc158,hc159,hc160,hc161,hc162,True.intro⟩

theorem hc164 : searchClosed 52 9 {47,431}=true := by decide +kernel

theorem hc165 : searchClosed 52 9 {47,281,383}=true := by decide +kernel

theorem hc166 : searchClosed 52 9 {47,281,431}=true := by decide +kernel

theorem hc167 : searchClosed 52 9 {47,383,431}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
