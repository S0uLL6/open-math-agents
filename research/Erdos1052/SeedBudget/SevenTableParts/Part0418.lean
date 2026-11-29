import SeedBudget.SevenTableParts.Part0417

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4740 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531}=true := by decide +kernel

theorem hc4741 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,6091}=true := by decide +kernel

theorem hc4742 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,8191}=true := by decide +kernel

theorem hc4743 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,6091,8191}=true := by decide +kernel

theorem hc4744 : searchClosed 49 12 {47,53,127,211,281,383,421,1123,1523,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1123,1523,1531}) [{47,53,127,211,281,383,421,1123,1523,1531},{47,53,127,211,281,383,421,1123,1523,1531,6091},{47,53,127,211,281,383,421,1123,1523,1531,8191},{47,53,127,211,281,383,421,1123,1523,1531,6091,8191}] (by decide +kernel) ⟨hc4740,hc4741,hc4742,hc4743,True.intro⟩

theorem hc4745 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,3061}=true := by decide +kernel

theorem hc4746 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,3061,6091}=true := by decide +kernel

theorem hc4747 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,3061,6121}=true := by decide +kernel

theorem hc4748 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,3061,8191}=true := by decide +kernel

theorem hc4749 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc4750 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc4751 : searchClosed 47 14 {47,53,127,211,281,383,421,1123,1523,1531,3061,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
