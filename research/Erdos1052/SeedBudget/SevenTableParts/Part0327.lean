import SeedBudget.SevenTableParts.Part0326

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3456 : searchClosed 49 12 {47,53,127,281,383,1531,3391}=true := by decide +kernel

theorem hc3457 : searchClosed 49 12 {47,53,127,281,383,1531,2543,3061}=true := by decide +kernel

theorem hc3458 : searchClosed 49 12 {47,53,127,281,383,1531,3061,3371}=true := by decide +kernel

theorem hc3459 : searchClosed 49 12 {47,53,127,281,383,1531,3061,3391}=true := by decide +kernel

theorem hc3460 : searchClosed 49 12 {47,53,127,281,383,1531,3371,3391}=true := by decide +kernel

theorem hc3461 : searchClosed 49 12 {47,53,127,281,383,1531,3061,3371,3391}=true := by decide +kernel

theorem hc3462 : searchClosed 50 11 {47,53,127,281,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,281,383,1531}) [{47,53,127,281,383,1531},{47,53,127,281,383,1531,2543},{47,53,127,281,383,1531,3061},{47,53,127,281,383,1531,3371},{47,53,127,281,383,1531,3391},{47,53,127,281,383,1531,2543,3061},{47,53,127,281,383,1531,3061,3371},{47,53,127,281,383,1531,3061,3391},{47,53,127,281,383,1531,3371,3391},{47,53,127,281,383,1531,3061,3371,3391}] (by decide +kernel) ⟨hc3452,hc3453,hc3454,hc3455,hc3456,hc3457,hc3458,hc3459,hc3460,hc3461,True.intro⟩

theorem hc3463 : searchClosed 50 11 {47,53,127,281,383,1123,1523}=true := by decide +kernel

theorem hc3464 : searchClosed 50 11 {47,53,127,281,383,1123,1531}=true := by decide +kernel

theorem hc3465 : searchClosed 50 11 {47,53,127,281,383,1523,1531}=true := by decide +kernel

theorem hc3466 : searchClosed 50 11 {47,53,127,281,383,1123,1523,1531}=true := by decide +kernel

theorem hc3467 : searchClosed 51 10 {47,53,127,281,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,281,383}) [{47,53,127,281,383},{47,53,127,281,383,1123},{47,53,127,281,383,1523},{47,53,127,281,383,1531},{47,53,127,281,383,1123,1523},{47,53,127,281,383,1123,1531},{47,53,127,281,383,1523,1531},{47,53,127,281,383,1123,1523,1531}] (by decide +kernel) ⟨hc3449,hc3450,hc3451,hc3462,hc3463,hc3464,hc3465,hc3466,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
