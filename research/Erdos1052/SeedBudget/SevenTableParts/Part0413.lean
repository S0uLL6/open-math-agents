import SeedBudget.SevenTableParts.Part0412

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4680 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,3371,8191}=true := by decide +kernel

theorem hc4681 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,3371,6121,8191}=true := by decide +kernel

theorem hc4682 : searchClosed 49 12 {47,53,127,211,281,383,421,1531,3061,3371}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1531,3061,3371}) [{47,53,127,211,281,383,421,1531,3061,3371},{47,53,127,211,281,383,421,1531,3061,3371,6121},{47,53,127,211,281,383,421,1531,3061,3371,8191},{47,53,127,211,281,383,421,1531,3061,3371,6121,8191}] (by decide +kernel) ⟨hc4678,hc4679,hc4680,hc4681,True.intro⟩

theorem hc4683 : searchClosed 50 11 {47,53,127,211,281,383,421,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,421,1531}) [{47,53,127,211,281,383,421,1531},{47,53,127,211,281,383,421,1531,3061},{47,53,127,211,281,383,421,1531,3371},{47,53,127,211,281,383,421,1531,3061,3371}] (by decide +kernel) ⟨hc4651,hc4676,hc4677,hc4682,True.intro⟩

theorem hc4684 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523}=true := by decide +kernel

theorem hc4685 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,6091}=true := by decide +kernel

theorem hc4686 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,8191}=true := by decide +kernel

theorem hc4687 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,6091,8191}=true := by decide +kernel

theorem hc4688 : searchClosed 49 12 {47,53,127,211,281,383,421,1123,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1123,1523}) [{47,53,127,211,281,383,421,1123,1523},{47,53,127,211,281,383,421,1123,1523,6091},{47,53,127,211,281,383,421,1123,1523,8191},{47,53,127,211,281,383,421,1123,1523,6091,8191}] (by decide +kernel) ⟨hc4684,hc4685,hc4686,hc4687,True.intro⟩

theorem hc4689 : searchClosed 50 11 {47,53,127,211,281,383,421,1123,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,421,1123,1523}) [{47,53,127,211,281,383,421,1123,1523}] (by decide +kernel) ⟨hc4688,True.intro⟩

theorem hc4690 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531}=true := by decide +kernel

theorem hc4691 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,5051}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
