import SeedBudget.SevenTableParts.Part0332

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3528 : searchClosed 51 10 {47,53,127,191,281}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,281}) [{47,53,127,191,281},{47,53,127,191,281,1123},{47,53,127,191,281,1523},{47,53,127,191,281,1123,1523}] (by decide +kernel) ⟨hc3522,hc3523,hc3524,hc3527,True.intro⟩

theorem hc3529 : searchClosed 50 11 {47,53,127,191,281,761}=true := by decide +kernel

theorem hc3530 : searchClosed 49 12 {47,53,127,191,281,761,1123}=true := by decide +kernel

theorem hc3531 : searchClosed 49 12 {47,53,127,191,281,761,1123,3391}=true := by decide +kernel

theorem hc3532 : searchClosed 50 11 {47,53,127,191,281,761,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,281,761,1123}) [{47,53,127,191,281,761,1123},{47,53,127,191,281,761,1123,3391}] (by decide +kernel) ⟨hc3530,hc3531,True.intro⟩

theorem hc3533 : searchClosed 51 10 {47,53,127,191,281,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,281,761}) [{47,53,127,191,281,761},{47,53,127,191,281,761,1123}] (by decide +kernel) ⟨hc3529,hc3532,True.intro⟩

theorem hc3534 : searchClosed 52 9 {47,53,127,191,281}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,281}) [{47,53,127,191,281},{47,53,127,191,281,761}] (by decide +kernel) ⟨hc3528,hc3533,True.intro⟩

theorem hc3535 : searchClosed 50 11 {47,53,127,191,317}=true := by decide +kernel

theorem hc3536 : searchClosed 50 11 {47,53,127,191,317,1523}=true := by decide +kernel

theorem hc3537 : searchClosed 50 11 {47,53,127,191,317,1901}=true := by decide +kernel

theorem hc3538 : searchClosed 51 10 {47,53,127,191,317}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,317}) [{47,53,127,191,317},{47,53,127,191,317,1523},{47,53,127,191,317,1901}] (by decide +kernel) ⟨hc3535,hc3536,hc3537,True.intro⟩

theorem hc3539 : searchClosed 51 10 {47,53,127,191,317,563}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
