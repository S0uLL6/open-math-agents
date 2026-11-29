import SeedBudget.SevenTableParts.Part0056

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1056 : searchClosed 50 11 {47,71,127,191,283,383,1523,1697}=true := by decide +kernel

theorem hc1057 : searchClosed 50 11 {47,71,127,191,283,383,1531,1697}=true := by decide +kernel

theorem hc1058 : searchClosed 50 11 {47,71,127,191,283,383,1523,1531,1697}=true := by decide +kernel

theorem hc1059 : searchClosed 51 10 {47,71,127,191,283,383}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,383}) [{47,71,127,191,283,383},{47,71,127,191,283,383,1151},{47,71,127,191,283,383,1523},{47,71,127,191,283,383,1531},{47,71,127,191,283,383,1697},{47,71,127,191,283,383,1151,1531},{47,71,127,191,283,383,1523,1531},{47,71,127,191,283,383,1523,1697},{47,71,127,191,283,383,1531,1697},{47,71,127,191,283,383,1523,1531,1697}] (by decide +kernel) ⟨hc1049,hc1050,hc1051,hc1052,hc1053,hc1054,hc1055,hc1056,hc1057,hc1058,True.intro⟩

theorem hc1060 : searchClosed 50 11 {47,71,127,191,283,383,563}=true := by decide +kernel

theorem hc1061 : searchClosed 50 11 {47,71,127,191,283,383,563,1523}=true := by decide +kernel

theorem hc1062 : searchClosed 50 11 {47,71,127,191,283,383,563,1531}=true := by decide +kernel

theorem hc1063 : searchClosed 50 11 {47,71,127,191,283,383,563,1697}=true := by decide +kernel

theorem hc1064 : searchClosed 49 12 {47,71,127,191,283,383,563,1523,1531}=true := by decide +kernel

theorem hc1065 : searchClosed 49 12 {47,71,127,191,283,383,563,1523,1531,2251}=true := by decide +kernel

theorem hc1066 : searchClosed 49 12 {47,71,127,191,283,383,563,1523,1531,3061}=true := by decide +kernel

theorem hc1067 : searchClosed 49 12 {47,71,127,191,283,383,563,1523,1531,2251,3061}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
