import SeedBudget.SevenTableParts.Part0331

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3516 : searchClosed 51 10 {47,53,127,191,761}=true := by decide +kernel

theorem hc3517 : searchClosed 51 10 {47,53,127,191,953}=true := by decide +kernel

theorem hc3518 : searchClosed 51 10 {47,53,127,191,563,761}=true := by decide +kernel

theorem hc3519 : searchClosed 51 10 {47,53,127,191,751,761}=true := by decide +kernel

theorem hc3520 : searchClosed 51 10 {47,53,127,191,751,953}=true := by decide +kernel

theorem hc3521 : searchClosed 52 9 {47,53,127,191}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191}) [{47,53,127,191},{47,53,127,191,563},{47,53,127,191,751},{47,53,127,191,761},{47,53,127,191,953},{47,53,127,191,563,761},{47,53,127,191,751,761},{47,53,127,191,751,953}] (by decide +kernel) ⟨hc3507,hc3510,hc3515,hc3516,hc3517,hc3518,hc3519,hc3520,True.intro⟩

theorem hc3522 : searchClosed 50 11 {47,53,127,191,281}=true := by decide +kernel

theorem hc3523 : searchClosed 50 11 {47,53,127,191,281,1123}=true := by decide +kernel

theorem hc3524 : searchClosed 50 11 {47,53,127,191,281,1523}=true := by decide +kernel

theorem hc3525 : searchClosed 49 12 {47,53,127,191,281,1123,1523}=true := by decide +kernel

theorem hc3526 : searchClosed 49 12 {47,53,127,191,281,1123,1523,3391}=true := by decide +kernel

theorem hc3527 : searchClosed 50 11 {47,53,127,191,281,1123,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,281,1123,1523}) [{47,53,127,191,281,1123,1523},{47,53,127,191,281,1123,1523,3391}] (by decide +kernel) ⟨hc3525,hc3526,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
