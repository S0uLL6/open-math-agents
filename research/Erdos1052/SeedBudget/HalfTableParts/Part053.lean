import SeedBudget.HalfTableParts.Part052

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1104 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061,8191}=true := by decide +kernel

theorem hc1105 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1106 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1107 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1108 : searchClosed 20 13 {47,53,127,211,383,751,761,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc1109 : searchClosed 21 12 {47,53,127,211,383,751,761,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,383,751,761,1531,3061}) [{47,53,127,211,383,751,761,1531,3061},{47,53,127,211,383,751,761,1531,3061,6007},{47,53,127,211,383,751,761,1531,3061,6121},{47,53,127,211,383,751,761,1531,3061,8191},{47,53,127,211,383,751,761,1531,3061,6007,6121},{47,53,127,211,383,751,761,1531,3061,6007,8191},{47,53,127,211,383,751,761,1531,3061,6121,8191},{47,53,127,211,383,751,761,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc1101,hc1102,hc1103,hc1104,hc1105,hc1106,hc1107,hc1108,True.intro⟩

theorem hc1110 : searchClosed 22 11 {47,53,127,211,383,751,761,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,751,761,1531}) [{47,53,127,211,383,751,761,1531},{47,53,127,211,383,751,761,1531,3061}] (by decide +kernel) ⟨hc1100,hc1109,True.intro⟩

theorem hc1111 : searchClosed 23 10 {47,53,127,211,383,751,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,383,751,761}) [{47,53,127,211,383,751,761},{47,53,127,211,383,751,761,1531}] (by decide +kernel) ⟨hc1099,hc1110,True.intro⟩

theorem hc1112 : searchClosed 24 9 {47,53,127,211,383}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211,383}) [{47,53,127,211,383},{47,53,127,211,383,563},{47,53,127,211,383,751},{47,53,127,211,383,761},{47,53,127,211,383,751,761}] (by decide +kernel) ⟨hc1089,hc1092,hc1097,hc1098,hc1111,True.intro⟩

theorem hc1113 : searchClosed 22 11 {47,53,127,211,421}=true := by decide +kernel

theorem hc1114 : searchClosed 22 11 {47,53,127,211,421,1151}=true := by decide +kernel

theorem hc1115 : searchClosed 22 11 {47,53,127,211,421,1523}=true := by decide +kernel

theorem hc1116 : searchClosed 23 10 {47,53,127,211,421}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,421}) [{47,53,127,211,421},{47,53,127,211,421,1151},{47,53,127,211,421,1523}] (by decide +kernel) ⟨hc1113,hc1114,hc1115,True.intro⟩

theorem hc1117 : searchClosed 22 11 {47,53,127,211,421,563}=true := by decide +kernel

theorem hc1118 : searchClosed 22 11 {47,53,127,211,421,563,1523}=true := by decide +kernel

theorem hc1119 : searchClosed 23 10 {47,53,127,211,421,563}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,421,563}) [{47,53,127,211,421,563},{47,53,127,211,421,563,1523}] (by decide +kernel) ⟨hc1117,hc1118,True.intro⟩

theorem hc1120 : searchClosed 22 11 {47,53,127,211,421,751}=true := by decide +kernel

theorem hc1121 : searchClosed 22 11 {47,53,127,211,421,751,1151}=true := by decide +kernel

theorem hc1122 : searchClosed 22 11 {47,53,127,211,421,751,1523}=true := by decide +kernel

theorem hc1123 : searchClosed 23 10 {47,53,127,211,421,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,421,751}) [{47,53,127,211,421,751},{47,53,127,211,421,751,1151},{47,53,127,211,421,751,1523}] (by decide +kernel) ⟨hc1120,hc1121,hc1122,True.intro⟩

theorem hc1124 : searchClosed 23 10 {47,53,127,211,421,761}=true := by decide +kernel

theorem hc1125 : searchClosed 23 10 {47,53,127,211,421,563,761}=true := by decide +kernel

theorem hc1126 : searchClosed 23 10 {47,53,127,211,421,751,761}=true := by decide +kernel

theorem hc1127 : searchClosed 24 9 {47,53,127,211,421}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211,421}) [{47,53,127,211,421},{47,53,127,211,421,563},{47,53,127,211,421,751},{47,53,127,211,421,761},{47,53,127,211,421,563,761},{47,53,127,211,421,751,761}] (by decide +kernel) ⟨hc1116,hc1119,hc1123,hc1124,hc1125,hc1126,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
