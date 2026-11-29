import SeedBudget.SevenTableParts.Part0413

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4692 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,6143}=true := by decide +kernel

theorem hc4693 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,6737}=true := by decide +kernel

theorem hc4694 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,8191}=true := by decide +kernel

theorem hc4695 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,5051,8191}=true := by decide +kernel

theorem hc4696 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,6143,8191}=true := by decide +kernel

theorem hc4697 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,6737,8191}=true := by decide +kernel

theorem hc4698 : searchClosed 49 12 {47,53,127,211,281,383,421,1123,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1123,1531}) [{47,53,127,211,281,383,421,1123,1531},{47,53,127,211,281,383,421,1123,1531,5051},{47,53,127,211,281,383,421,1123,1531,6143},{47,53,127,211,281,383,421,1123,1531,6737},{47,53,127,211,281,383,421,1123,1531,8191},{47,53,127,211,281,383,421,1123,1531,5051,8191},{47,53,127,211,281,383,421,1123,1531,6143,8191},{47,53,127,211,281,383,421,1123,1531,6737,8191}] (by decide +kernel) ⟨hc4690,hc4691,hc4692,hc4693,hc4694,hc4695,hc4696,hc4697,True.intro⟩

theorem hc4699 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061}=true := by decide +kernel

theorem hc4700 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,5051}=true := by decide +kernel

theorem hc4701 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,6121}=true := by decide +kernel

theorem hc4702 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,6143}=true := by decide +kernel

theorem hc4703 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,1531,3061,6737}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
