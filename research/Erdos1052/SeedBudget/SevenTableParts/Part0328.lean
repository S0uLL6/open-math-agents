import SeedBudget.SevenTableParts.Part0327

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3468 : searchClosed 50 11 {47,53,127,281,383,761}=true := by decide +kernel

theorem hc3469 : searchClosed 50 11 {47,53,127,281,383,761,1123}=true := by decide +kernel

theorem hc3470 : searchClosed 50 11 {47,53,127,281,383,761,1531}=true := by decide +kernel

theorem hc3471 : searchClosed 50 11 {47,53,127,281,383,761,1123,1531}=true := by decide +kernel

theorem hc3472 : searchClosed 51 10 {47,53,127,281,383,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,281,383,761}) [{47,53,127,281,383,761},{47,53,127,281,383,761,1123},{47,53,127,281,383,761,1531},{47,53,127,281,383,761,1123,1531}] (by decide +kernel) ⟨hc3468,hc3469,hc3470,hc3471,True.intro⟩

theorem hc3473 : searchClosed 52 9 {47,53,127,281,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,281,383}) [{47,53,127,281,383},{47,53,127,281,383,761}] (by decide +kernel) ⟨hc3467,hc3472,True.intro⟩

theorem hc3474 : searchClosed 50 11 {47,53,127,317,383}=true := by decide +kernel

theorem hc3475 : searchClosed 50 11 {47,53,127,317,383,1523}=true := by decide +kernel

theorem hc3476 : searchClosed 50 11 {47,53,127,317,383,1531}=true := by decide +kernel

theorem hc3477 : searchClosed 50 11 {47,53,127,317,383,1901}=true := by decide +kernel

theorem hc3478 : searchClosed 50 11 {47,53,127,317,383,1523,1531}=true := by decide +kernel

theorem hc3479 : searchClosed 50 11 {47,53,127,317,383,1531,1901}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
