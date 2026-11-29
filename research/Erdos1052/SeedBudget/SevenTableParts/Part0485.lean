import SeedBudget.SevenTableParts.Part0484

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5520 : searchClosed 50 11 {47,53,127,191,211,281,421,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,421,1123}) [{47,53,127,191,211,281,421,1123}] (by decide +kernel) ⟨hc5519,True.intro⟩

theorem hc5521 : searchClosed 48 13 {47,53,127,191,211,281,421,1523}=true := by decide +kernel

theorem hc5522 : searchClosed 48 13 {47,53,127,191,211,281,421,1523,6091}=true := by decide +kernel

theorem hc5523 : searchClosed 48 13 {47,53,127,191,211,281,421,1523,8191}=true := by decide +kernel

theorem hc5524 : searchClosed 48 13 {47,53,127,191,211,281,421,1523,6091,8191}=true := by decide +kernel

theorem hc5525 : searchClosed 49 12 {47,53,127,191,211,281,421,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,421,1523}) [{47,53,127,191,211,281,421,1523},{47,53,127,191,211,281,421,1523,6091},{47,53,127,191,211,281,421,1523,8191},{47,53,127,191,211,281,421,1523,6091,8191}] (by decide +kernel) ⟨hc5521,hc5522,hc5523,hc5524,True.intro⟩

theorem hc5526 : searchClosed 50 11 {47,53,127,191,211,281,421,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,421,1523}) [{47,53,127,191,211,281,421,1523}] (by decide +kernel) ⟨hc5525,True.intro⟩

theorem hc5527 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,1523}=true := by decide +kernel

theorem hc5528 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,6091}=true := by decide +kernel

theorem hc5529 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,6091,53887}=true := by decide +kernel

theorem hc5530 : searchClosed 46 15 {47,53,127,191,211,281,421,1123,1523,6091}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,281,421,1123,1523,6091}) [{47,53,127,191,211,281,421,1123,1523,6091},{47,53,127,191,211,281,421,1123,1523,6091,53887}] (by decide +kernel) ⟨hc5528,hc5529,True.intro⟩

theorem hc5531 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,1523,6091}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,281,421,1123,1523,6091}) [{47,53,127,191,211,281,421,1123,1523,6091}] (by decide +kernel) ⟨hc5530,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
