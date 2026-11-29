import SeedBudget.HalfTableParts.Part050

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1056 : searchClosed 20 13 {47,53,127,191,383,751,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc1057 : searchClosed 20 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121,6781,8191}=true := by decide +kernel

theorem hc1058 : searchClosed 21 12 {47,53,127,191,383,751,1531,3061,3391}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,383,751,1531,3061,3391}) [{47,53,127,191,383,751,1531,3061,3391,6007,6121},{47,53,127,191,383,751,1531,3061,3391,6007,6121,6781},{47,53,127,191,383,751,1531,3061,3391,6007,6121,8191},{47,53,127,191,383,751,1531,3061,3391,6007,6781,8191},{47,53,127,191,383,751,1531,3061,3391,6121,6781,8191},{47,53,127,191,383,751,1531,3061,3391,6007,6121,6781,8191}] (by decide +kernel) ⟨hc1052,hc1053,hc1054,hc1055,hc1056,hc1057,True.intro⟩

theorem hc1059 : searchClosed 22 11 {47,53,127,191,383,751,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,383,751,1531}) [{47,53,127,191,383,751,1531},{47,53,127,191,383,751,1531,3061},{47,53,127,191,383,751,1531,3391},{47,53,127,191,383,751,1531,3061,3391}] (by decide +kernel) ⟨hc1049,hc1050,hc1051,hc1058,True.intro⟩

theorem hc1060 : searchClosed 23 10 {47,53,127,191,383,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,383,751}) [{47,53,127,191,383,751},{47,53,127,191,383,751,1531}] (by decide +kernel) ⟨hc1048,hc1059,True.intro⟩

theorem hc1061 : searchClosed 24 9 {47,53,127,191,383}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,383}) [{47,53,127,191,383},{47,53,127,191,383,751}] (by decide +kernel) ⟨hc1047,hc1060,True.intro⟩

theorem hc1062 : searchClosed 25 8 {47,53,127,191}=true := close_split (k:=24) (L:=8) (P:={47,53,127,191}) [{47,53,127,191},{47,53,127,191,281},{47,53,127,191,317},{47,53,127,191,383}] (by decide +kernel) ⟨hc1037,hc1041,hc1044,hc1061,True.intro⟩

theorem hc1063 : searchClosed 22 11 {47,53,127,211}=true := by decide +kernel

theorem hc1064 : searchClosed 22 11 {47,53,127,211,1151}=true := by decide +kernel

theorem hc1065 : searchClosed 22 11 {47,53,127,211,1523}=true := by decide +kernel

theorem hc1066 : searchClosed 23 10 {47,53,127,211}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211}) [{47,53,127,211},{47,53,127,211,1151},{47,53,127,211,1523}] (by decide +kernel) ⟨hc1063,hc1064,hc1065,True.intro⟩

theorem hc1067 : searchClosed 22 11 {47,53,127,211,563}=true := by decide +kernel

theorem hc1068 : searchClosed 22 11 {47,53,127,211,563,1523}=true := by decide +kernel

theorem hc1069 : searchClosed 23 10 {47,53,127,211,563}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,563}) [{47,53,127,211,563},{47,53,127,211,563,1523}] (by decide +kernel) ⟨hc1067,hc1068,True.intro⟩

theorem hc1070 : searchClosed 22 11 {47,53,127,211,751}=true := by decide +kernel

theorem hc1071 : searchClosed 22 11 {47,53,127,211,751,1151}=true := by decide +kernel

theorem hc1072 : searchClosed 22 11 {47,53,127,211,751,1523}=true := by decide +kernel

theorem hc1073 : searchClosed 23 10 {47,53,127,211,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,751}) [{47,53,127,211,751},{47,53,127,211,751,1151},{47,53,127,211,751,1523}] (by decide +kernel) ⟨hc1070,hc1071,hc1072,True.intro⟩

theorem hc1074 : searchClosed 23 10 {47,53,127,211,761}=true := by decide +kernel

theorem hc1075 : searchClosed 23 10 {47,53,127,211,563,761}=true := by decide +kernel

theorem hc1076 : searchClosed 23 10 {47,53,127,211,751,761}=true := by decide +kernel

theorem hc1077 : searchClosed 24 9 {47,53,127,211}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211}) [{47,53,127,211},{47,53,127,211,563},{47,53,127,211,751},{47,53,127,211,761},{47,53,127,211,563,761},{47,53,127,211,751,761}] (by decide +kernel) ⟨hc1066,hc1069,hc1073,hc1074,hc1075,hc1076,True.intro⟩

theorem hc1078 : searchClosed 22 11 {47,53,127,211,281}=true := by decide +kernel

theorem hc1079 : searchClosed 22 11 {47,53,127,211,281,1123}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
