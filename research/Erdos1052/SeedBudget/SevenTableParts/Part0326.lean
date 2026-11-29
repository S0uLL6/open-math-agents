import SeedBudget.SevenTableParts.Part0325

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3432 : searchClosed 52 9 {47,53,127,431}=true := close_split (k:=51) (L:=9) (P:={47,53,127,431}) [{47,53,127,431},{47,53,127,431,751}] (by decide +kernel) ⟨hc3430,hc3431,True.intro⟩

theorem hc3433 : searchClosed 50 11 {47,53,127,281,317}=true := by decide +kernel

theorem hc3434 : searchClosed 50 11 {47,53,127,281,317,1123}=true := by decide +kernel

theorem hc3435 : searchClosed 50 11 {47,53,127,281,317,1523}=true := by decide +kernel

theorem hc3436 : searchClosed 50 11 {47,53,127,281,317,1901}=true := by decide +kernel

theorem hc3437 : searchClosed 50 11 {47,53,127,281,317,1123,1523}=true := by decide +kernel

theorem hc3438 : searchClosed 50 11 {47,53,127,281,317,1123,1901}=true := by decide +kernel

theorem hc3439 : searchClosed 51 10 {47,53,127,281,317}=true := close_split (k:=50) (L:=10) (P:={47,53,127,281,317}) [{47,53,127,281,317},{47,53,127,281,317,1123},{47,53,127,281,317,1523},{47,53,127,281,317,1901},{47,53,127,281,317,1123,1523},{47,53,127,281,317,1123,1901}] (by decide +kernel) ⟨hc3433,hc3434,hc3435,hc3436,hc3437,hc3438,True.intro⟩

theorem hc3440 : searchClosed 51 10 {47,53,127,281,317,761}=true := by decide +kernel

theorem hc3441 : searchClosed 52 9 {47,53,127,281,317}=true := close_split (k:=51) (L:=9) (P:={47,53,127,281,317}) [{47,53,127,281,317},{47,53,127,281,317,761}] (by decide +kernel) ⟨hc3439,hc3440,True.intro⟩

theorem hc3442 : searchClosed 49 12 {47,53,127,281,383}=true := by decide +kernel

theorem hc3443 : searchClosed 49 12 {47,53,127,281,383,2297}=true := by decide +kernel

theorem hc3444 : searchClosed 49 12 {47,53,127,281,383,2543}=true := by decide +kernel

theorem hc3445 : searchClosed 49 12 {47,53,127,281,383,3371}=true := by decide +kernel

theorem hc3446 : searchClosed 49 12 {47,53,127,281,383,3391}=true := by decide +kernel

theorem hc3447 : searchClosed 49 12 {47,53,127,281,383,2297,3391}=true := by decide +kernel

theorem hc3448 : searchClosed 49 12 {47,53,127,281,383,3371,3391}=true := by decide +kernel

theorem hc3449 : searchClosed 50 11 {47,53,127,281,383}=true := close_split (k:=49) (L:=11) (P:={47,53,127,281,383}) [{47,53,127,281,383},{47,53,127,281,383,2297},{47,53,127,281,383,2543},{47,53,127,281,383,3371},{47,53,127,281,383,3391},{47,53,127,281,383,2297,3391},{47,53,127,281,383,3371,3391}] (by decide +kernel) ⟨hc3442,hc3443,hc3444,hc3445,hc3446,hc3447,hc3448,True.intro⟩

theorem hc3450 : searchClosed 50 11 {47,53,127,281,383,1123}=true := by decide +kernel

theorem hc3451 : searchClosed 50 11 {47,53,127,281,383,1523}=true := by decide +kernel

theorem hc3452 : searchClosed 49 12 {47,53,127,281,383,1531}=true := by decide +kernel

theorem hc3453 : searchClosed 49 12 {47,53,127,281,383,1531,2543}=true := by decide +kernel

theorem hc3454 : searchClosed 49 12 {47,53,127,281,383,1531,3061}=true := by decide +kernel

theorem hc3455 : searchClosed 49 12 {47,53,127,281,383,1531,3371}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
