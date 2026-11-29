import SeedBudget.SevenTableParts.Part0409

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4644 : searchClosed 50 11 {47,53,127,211,281,383,421,1523}=true := by decide +kernel

theorem hc4645 : searchClosed 48 13 {47,53,127,211,281,383,421,1531}=true := by decide +kernel

theorem hc4646 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,5051}=true := by decide +kernel

theorem hc4647 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,6143}=true := by decide +kernel

theorem hc4648 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,8191}=true := by decide +kernel

theorem hc4649 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,5051,8191}=true := by decide +kernel

theorem hc4650 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,6143,8191}=true := by decide +kernel

theorem hc4651 : searchClosed 49 12 {47,53,127,211,281,383,421,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1531}) [{47,53,127,211,281,383,421,1531},{47,53,127,211,281,383,421,1531,5051},{47,53,127,211,281,383,421,1531,6143},{47,53,127,211,281,383,421,1531,8191},{47,53,127,211,281,383,421,1531,5051,8191},{47,53,127,211,281,383,421,1531,6143,8191}] (by decide +kernel) ⟨hc4645,hc4646,hc4647,hc4648,hc4649,hc4650,True.intro⟩

theorem hc4652 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061}=true := by decide +kernel

theorem hc4653 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,5051}=true := by decide +kernel

theorem hc4654 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,6121}=true := by decide +kernel

theorem hc4655 : searchClosed 48 13 {47,53,127,211,281,383,421,1531,3061,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
