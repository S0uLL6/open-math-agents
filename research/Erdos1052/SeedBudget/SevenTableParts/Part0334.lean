import SeedBudget.SevenTableParts.Part0333

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3540 : searchClosed 50 11 {47,53,127,191,317,751}=true := by decide +kernel

theorem hc3541 : searchClosed 50 11 {47,53,127,191,317,751,1523}=true := by decide +kernel

theorem hc3542 : searchClosed 50 11 {47,53,127,191,317,751,1901}=true := by decide +kernel

theorem hc3543 : searchClosed 51 10 {47,53,127,191,317,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,317,751}) [{47,53,127,191,317,751},{47,53,127,191,317,751,1523},{47,53,127,191,317,751,1901}] (by decide +kernel) ⟨hc3540,hc3541,hc3542,True.intro⟩

theorem hc3544 : searchClosed 51 10 {47,53,127,191,317,761}=true := by decide +kernel

theorem hc3545 : searchClosed 51 10 {47,53,127,191,317,751,761}=true := by decide +kernel

theorem hc3546 : searchClosed 52 9 {47,53,127,191,317}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,317}) [{47,53,127,191,317},{47,53,127,191,317,563},{47,53,127,191,317,751},{47,53,127,191,317,761},{47,53,127,191,317,751,761}] (by decide +kernel) ⟨hc3538,hc3539,hc3543,hc3544,hc3545,True.intro⟩

theorem hc3547 : searchClosed 50 11 {47,53,127,191,383}=true := by decide +kernel

theorem hc3548 : searchClosed 50 11 {47,53,127,191,383,1523}=true := by decide +kernel

theorem hc3549 : searchClosed 50 11 {47,53,127,191,383,1531}=true := by decide +kernel

theorem hc3550 : searchClosed 50 11 {47,53,127,191,383,1523,1531}=true := by decide +kernel

theorem hc3551 : searchClosed 51 10 {47,53,127,191,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,383}) [{47,53,127,191,383},{47,53,127,191,383,1523},{47,53,127,191,383,1531},{47,53,127,191,383,1523,1531}] (by decide +kernel) ⟨hc3547,hc3548,hc3549,hc3550,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
