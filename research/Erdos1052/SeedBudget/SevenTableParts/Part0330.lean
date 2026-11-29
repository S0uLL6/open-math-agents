import SeedBudget.SevenTableParts.Part0329

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3492 : searchClosed 51 10 {47,53,127,317,383,751,761}=true := by decide +kernel

theorem hc3493 : searchClosed 52 9 {47,53,127,317,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,317,383}) [{47,53,127,317,383},{47,53,127,317,383,563},{47,53,127,317,383,751},{47,53,127,317,383,761},{47,53,127,317,383,751,761}] (by decide +kernel) ⟨hc3480,hc3483,hc3490,hc3491,hc3492,True.intro⟩

theorem hc3494 : searchClosed 50 11 {47,53,127,281,317,383}=true := by decide +kernel

theorem hc3495 : searchClosed 50 11 {47,53,127,281,317,383,1123}=true := by decide +kernel

theorem hc3496 : searchClosed 50 11 {47,53,127,281,317,383,1531}=true := by decide +kernel

theorem hc3497 : searchClosed 49 12 {47,53,127,281,317,383,1123,1531}=true := by decide +kernel

theorem hc3498 : searchClosed 49 12 {47,53,127,281,317,383,1123,1531,3061}=true := by decide +kernel

theorem hc3499 : searchClosed 50 11 {47,53,127,281,317,383,1123,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,281,317,383,1123,1531}) [{47,53,127,281,317,383,1123,1531},{47,53,127,281,317,383,1123,1531,3061}] (by decide +kernel) ⟨hc3497,hc3498,True.intro⟩

theorem hc3500 : searchClosed 51 10 {47,53,127,281,317,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,281,317,383}) [{47,53,127,281,317,383},{47,53,127,281,317,383,1123},{47,53,127,281,317,383,1531},{47,53,127,281,317,383,1123,1531}] (by decide +kernel) ⟨hc3494,hc3495,hc3496,hc3499,True.intro⟩

theorem hc3501 : searchClosed 52 9 {47,53,127,281,317,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,281,317,383}) [{47,53,127,281,317,383}] (by decide +kernel) ⟨hc3500,True.intro⟩

theorem hc3502 : searchClosed 53 8 {47,53,127}=true := close_split (k:=52) (L:=8) (P:={47,53,127}) [{47,53,127},{47,53,127,281},{47,53,127,317},{47,53,127,383},{47,53,127,431},{47,53,127,281,317},{47,53,127,281,383},{47,53,127,317,383},{47,53,127,281,317,383}] (by decide +kernel) ⟨hc3322,hc3336,hc3356,hc3429,hc3432,hc3441,hc3473,hc3493,hc3501,True.intro⟩

theorem hc3503 : searchClosed 50 11 {47,53,127,191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
