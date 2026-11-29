import SeedBudget.HalfTableParts.Part051

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1080 : searchClosed 22 11 {47,53,127,211,281,1523}=true := by decide +kernel

theorem hc1081 : searchClosed 22 11 {47,53,127,211,281,1123,1523}=true := by decide +kernel

theorem hc1082 : searchClosed 23 10 {47,53,127,211,281}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,281}) [{47,53,127,211,281},{47,53,127,211,281,1123},{47,53,127,211,281,1523},{47,53,127,211,281,1123,1523}] (by decide +kernel) ⟨hc1078,hc1079,hc1080,hc1081,True.intro⟩

theorem hc1083 : searchClosed 23 10 {47,53,127,211,281,761}=true := by decide +kernel

theorem hc1084 : searchClosed 24 9 {47,53,127,211,281}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211,281}) [{47,53,127,211,281},{47,53,127,211,281,761}] (by decide +kernel) ⟨hc1082,hc1083,True.intro⟩

theorem hc1085 : searchClosed 22 11 {47,53,127,211,383}=true := by decide +kernel

theorem hc1086 : searchClosed 22 11 {47,53,127,211,383,1523}=true := by decide +kernel

theorem hc1087 : searchClosed 22 11 {47,53,127,211,383,1531}=true := by decide +kernel

theorem hc1088 : searchClosed 22 11 {47,53,127,211,383,1523,1531}=true := by decide +kernel

theorem hc1089 : searchClosed 23 10 {47,53,127,211,383}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,383}) [{47,53,127,211,383},{47,53,127,211,383,1523},{47,53,127,211,383,1531},{47,53,127,211,383,1523,1531}] (by decide +kernel) ⟨hc1085,hc1086,hc1087,hc1088,True.intro⟩

theorem hc1090 : searchClosed 22 11 {47,53,127,211,383,563}=true := by decide +kernel

theorem hc1091 : searchClosed 22 11 {47,53,127,211,383,563,1531}=true := by decide +kernel

theorem hc1092 : searchClosed 23 10 {47,53,127,211,383,563}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,383,563}) [{47,53,127,211,383,563},{47,53,127,211,383,563,1531}] (by decide +kernel) ⟨hc1090,hc1091,True.intro⟩

theorem hc1093 : searchClosed 22 11 {47,53,127,211,383,751}=true := by decide +kernel

theorem hc1094 : searchClosed 22 11 {47,53,127,211,383,751,1523}=true := by decide +kernel

theorem hc1095 : searchClosed 22 11 {47,53,127,211,383,751,1531}=true := by decide +kernel

theorem hc1096 : searchClosed 22 11 {47,53,127,211,383,751,1523,1531}=true := by decide +kernel

theorem hc1097 : searchClosed 23 10 {47,53,127,211,383,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,383,751}) [{47,53,127,211,383,751},{47,53,127,211,383,751,1523},{47,53,127,211,383,751,1531},{47,53,127,211,383,751,1523,1531}] (by decide +kernel) ⟨hc1093,hc1094,hc1095,hc1096,True.intro⟩

theorem hc1098 : searchClosed 23 10 {47,53,127,211,383,761}=true := by decide +kernel

theorem hc1099 : searchClosed 22 11 {47,53,127,211,383,751,761}=true := by decide +kernel

theorem hc1100 : searchClosed 21 12 {47,53,127,211,383,751,761,1531}=true := by decide +kernel

theorem hc1101 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061}=true := by decide +kernel

theorem hc1102 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061,6007}=true := by decide +kernel

theorem hc1103 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061,6121}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
