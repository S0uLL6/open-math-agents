import SeedBudget.SevenTableParts.Part0057

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1068 : searchClosed 50 11 {47,71,127,191,283,383,563,1523,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,283,383,563,1523,1531}) [{47,71,127,191,283,383,563,1523,1531},{47,71,127,191,283,383,563,1523,1531,2251},{47,71,127,191,283,383,563,1523,1531,3061},{47,71,127,191,283,383,563,1523,1531,2251,3061}] (by decide +kernel) ⟨hc1064,hc1065,hc1066,hc1067,True.intro⟩

theorem hc1069 : searchClosed 50 11 {47,71,127,191,283,383,563,1531,1697}=true := by decide +kernel

theorem hc1070 : searchClosed 51 10 {47,71,127,191,283,383,563}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,383,563}) [{47,71,127,191,283,383,563},{47,71,127,191,283,383,563,1523},{47,71,127,191,283,383,563,1531},{47,71,127,191,283,383,563,1697},{47,71,127,191,283,383,563,1523,1531},{47,71,127,191,283,383,563,1531,1697}] (by decide +kernel) ⟨hc1060,hc1061,hc1062,hc1063,hc1068,hc1069,True.intro⟩

theorem hc1071 : searchClosed 50 11 {47,71,127,191,283,383,751}=true := by decide +kernel

theorem hc1072 : searchClosed 50 11 {47,71,127,191,283,383,751,1151}=true := by decide +kernel

theorem hc1073 : searchClosed 50 11 {47,71,127,191,283,383,751,1523}=true := by decide +kernel

theorem hc1074 : searchClosed 50 11 {47,71,127,191,283,383,751,1531}=true := by decide +kernel

theorem hc1075 : searchClosed 50 11 {47,71,127,191,283,383,751,1697}=true := by decide +kernel

theorem hc1076 : searchClosed 50 11 {47,71,127,191,283,383,751,1151,1531}=true := by decide +kernel

theorem hc1077 : searchClosed 50 11 {47,71,127,191,283,383,751,1523,1531}=true := by decide +kernel

theorem hc1078 : searchClosed 50 11 {47,71,127,191,283,383,751,1523,1697}=true := by decide +kernel

theorem hc1079 : searchClosed 50 11 {47,71,127,191,283,383,751,1531,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
