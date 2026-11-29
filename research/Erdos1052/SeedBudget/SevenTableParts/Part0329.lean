import SeedBudget.SevenTableParts.Part0328

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3480 : searchClosed 51 10 {47,53,127,317,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,317,383}) [{47,53,127,317,383},{47,53,127,317,383,1523},{47,53,127,317,383,1531},{47,53,127,317,383,1901},{47,53,127,317,383,1523,1531},{47,53,127,317,383,1531,1901}] (by decide +kernel) ⟨hc3474,hc3475,hc3476,hc3477,hc3478,hc3479,True.intro⟩

theorem hc3481 : searchClosed 50 11 {47,53,127,317,383,563}=true := by decide +kernel

theorem hc3482 : searchClosed 50 11 {47,53,127,317,383,563,1531}=true := by decide +kernel

theorem hc3483 : searchClosed 51 10 {47,53,127,317,383,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,317,383,563}) [{47,53,127,317,383,563},{47,53,127,317,383,563,1531}] (by decide +kernel) ⟨hc3481,hc3482,True.intro⟩

theorem hc3484 : searchClosed 50 11 {47,53,127,317,383,751}=true := by decide +kernel

theorem hc3485 : searchClosed 50 11 {47,53,127,317,383,751,1523}=true := by decide +kernel

theorem hc3486 : searchClosed 50 11 {47,53,127,317,383,751,1531}=true := by decide +kernel

theorem hc3487 : searchClosed 50 11 {47,53,127,317,383,751,1901}=true := by decide +kernel

theorem hc3488 : searchClosed 50 11 {47,53,127,317,383,751,1523,1531}=true := by decide +kernel

theorem hc3489 : searchClosed 50 11 {47,53,127,317,383,751,1531,1901}=true := by decide +kernel

theorem hc3490 : searchClosed 51 10 {47,53,127,317,383,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,317,383,751}) [{47,53,127,317,383,751},{47,53,127,317,383,751,1523},{47,53,127,317,383,751,1531},{47,53,127,317,383,751,1901},{47,53,127,317,383,751,1523,1531},{47,53,127,317,383,751,1531,1901}] (by decide +kernel) ⟨hc3484,hc3485,hc3486,hc3487,hc3488,hc3489,True.intro⟩

theorem hc3491 : searchClosed 51 10 {47,53,127,317,383,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
