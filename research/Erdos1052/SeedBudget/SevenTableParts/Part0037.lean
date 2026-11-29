import SeedBudget.SevenTableParts.Part0036

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc816 : searchClosed 51 10 {47,71,127,283,383}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383}) [{47,71,127,283,383},{47,71,127,283,383,1151},{47,71,127,283,383,1523},{47,71,127,283,383,1531},{47,71,127,283,383,1697},{47,71,127,283,383,1151,1523},{47,71,127,283,383,1151,1531},{47,71,127,283,383,1151,1697},{47,71,127,283,383,1523,1531},{47,71,127,283,383,1523,1697},{47,71,127,283,383,1531,1697},{47,71,127,283,383,1151,1523,1531},{47,71,127,283,383,1151,1531,1697},{47,71,127,283,383,1523,1531,1697}] (by decide +kernel) ⟨hc802,hc803,hc804,hc805,hc806,hc807,hc808,hc809,hc810,hc811,hc812,hc813,hc814,hc815,True.intro⟩

theorem hc817 : searchClosed 50 11 {47,71,127,283,383,563}=true := by decide +kernel

theorem hc818 : searchClosed 50 11 {47,71,127,283,383,563,1151}=true := by decide +kernel

theorem hc819 : searchClosed 50 11 {47,71,127,283,383,563,1523}=true := by decide +kernel

theorem hc820 : searchClosed 50 11 {47,71,127,283,383,563,1531}=true := by decide +kernel

theorem hc821 : searchClosed 50 11 {47,71,127,283,383,563,1697}=true := by decide +kernel

theorem hc822 : searchClosed 50 11 {47,71,127,283,383,563,1151,1531}=true := by decide +kernel

theorem hc823 : searchClosed 50 11 {47,71,127,283,383,563,1523,1531}=true := by decide +kernel

theorem hc824 : searchClosed 50 11 {47,71,127,283,383,563,1523,1697}=true := by decide +kernel

theorem hc825 : searchClosed 50 11 {47,71,127,283,383,563,1531,1697}=true := by decide +kernel

theorem hc826 : searchClosed 50 11 {47,71,127,283,383,563,1523,1531,1697}=true := by decide +kernel

theorem hc827 : searchClosed 51 10 {47,71,127,283,383,563}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383,563}) [{47,71,127,283,383,563},{47,71,127,283,383,563,1151},{47,71,127,283,383,563,1523},{47,71,127,283,383,563,1531},{47,71,127,283,383,563,1697},{47,71,127,283,383,563,1151,1531},{47,71,127,283,383,563,1523,1531},{47,71,127,283,383,563,1523,1697},{47,71,127,283,383,563,1531,1697},{47,71,127,283,383,563,1523,1531,1697}] (by decide +kernel) ⟨hc817,hc818,hc819,hc820,hc821,hc822,hc823,hc824,hc825,hc826,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
