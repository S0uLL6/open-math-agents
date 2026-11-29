import SeedBudget.SevenTableParts.Part0330

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3504 : searchClosed 50 11 {47,53,127,191,1151}=true := by decide +kernel

theorem hc3505 : searchClosed 50 11 {47,53,127,191,1523}=true := by decide +kernel

theorem hc3506 : searchClosed 50 11 {47,53,127,191,1907}=true := by decide +kernel

theorem hc3507 : searchClosed 51 10 {47,53,127,191}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191}) [{47,53,127,191},{47,53,127,191,1151},{47,53,127,191,1523},{47,53,127,191,1907}] (by decide +kernel) ⟨hc3503,hc3504,hc3505,hc3506,True.intro⟩

theorem hc3508 : searchClosed 50 11 {47,53,127,191,563}=true := by decide +kernel

theorem hc3509 : searchClosed 50 11 {47,53,127,191,563,1523}=true := by decide +kernel

theorem hc3510 : searchClosed 51 10 {47,53,127,191,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,563}) [{47,53,127,191,563},{47,53,127,191,563,1523}] (by decide +kernel) ⟨hc3508,hc3509,True.intro⟩

theorem hc3511 : searchClosed 50 11 {47,53,127,191,751}=true := by decide +kernel

theorem hc3512 : searchClosed 50 11 {47,53,127,191,751,1151}=true := by decide +kernel

theorem hc3513 : searchClosed 50 11 {47,53,127,191,751,1523}=true := by decide +kernel

theorem hc3514 : searchClosed 50 11 {47,53,127,191,751,1907}=true := by decide +kernel

theorem hc3515 : searchClosed 51 10 {47,53,127,191,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,751}) [{47,53,127,191,751},{47,53,127,191,751,1151},{47,53,127,191,751,1523},{47,53,127,191,751,1907}] (by decide +kernel) ⟨hc3511,hc3512,hc3513,hc3514,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
