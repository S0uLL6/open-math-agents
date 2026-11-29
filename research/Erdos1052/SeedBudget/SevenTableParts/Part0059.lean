import SeedBudget.SevenTableParts.Part0058

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1080 : searchClosed 50 11 {47,71,127,191,283,383,751,1523,1531,1697}=true := by decide +kernel

theorem hc1081 : searchClosed 51 10 {47,71,127,191,283,383,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,383,751}) [{47,71,127,191,283,383,751},{47,71,127,191,283,383,751,1151},{47,71,127,191,283,383,751,1523},{47,71,127,191,283,383,751,1531},{47,71,127,191,283,383,751,1697},{47,71,127,191,283,383,751,1151,1531},{47,71,127,191,283,383,751,1523,1531},{47,71,127,191,283,383,751,1523,1697},{47,71,127,191,283,383,751,1531,1697},{47,71,127,191,283,383,751,1523,1531,1697}] (by decide +kernel) ⟨hc1071,hc1072,hc1073,hc1074,hc1075,hc1076,hc1077,hc1078,hc1079,hc1080,True.intro⟩

theorem hc1082 : searchClosed 50 11 {47,71,127,191,283,383,761}=true := by decide +kernel

theorem hc1083 : searchClosed 50 11 {47,71,127,191,283,383,761,1531}=true := by decide +kernel

theorem hc1084 : searchClosed 50 11 {47,71,127,191,283,383,761,1697}=true := by decide +kernel

theorem hc1085 : searchClosed 50 11 {47,71,127,191,283,383,761,1531,1697}=true := by decide +kernel

theorem hc1086 : searchClosed 51 10 {47,71,127,191,283,383,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,383,761}) [{47,71,127,191,283,383,761},{47,71,127,191,283,383,761,1531},{47,71,127,191,283,383,761,1697},{47,71,127,191,283,383,761,1531,1697}] (by decide +kernel) ⟨hc1082,hc1083,hc1084,hc1085,True.intro⟩

theorem hc1087 : searchClosed 50 11 {47,71,127,191,283,383,563,761}=true := by decide +kernel

theorem hc1088 : searchClosed 49 12 {47,71,127,191,283,383,563,761,1531}=true := by decide +kernel

theorem hc1089 : searchClosed 49 12 {47,71,127,191,283,383,563,761,1531,2251}=true := by decide +kernel

theorem hc1090 : searchClosed 49 12 {47,71,127,191,283,383,563,761,1531,3061}=true := by decide +kernel

theorem hc1091 : searchClosed 49 12 {47,71,127,191,283,383,563,761,1531,2251,3061}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
