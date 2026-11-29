import SeedBudget.HalfTableParts.Part049

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1032 : searchClosed 22 11 {47,53,127,191,751}=true := by decide +kernel

theorem hc1033 : searchClosed 22 11 {47,53,127,191,751,1523}=true := by decide +kernel

theorem hc1034 : searchClosed 23 10 {47,53,127,191,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,751}) [{47,53,127,191,751},{47,53,127,191,751,1523}] (by decide +kernel) ⟨hc1032,hc1033,True.intro⟩

theorem hc1035 : searchClosed 23 10 {47,53,127,191,761}=true := by decide +kernel

theorem hc1036 : searchClosed 23 10 {47,53,127,191,751,761}=true := by decide +kernel

theorem hc1037 : searchClosed 24 9 {47,53,127,191}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191}) [{47,53,127,191},{47,53,127,191,563},{47,53,127,191,751},{47,53,127,191,761},{47,53,127,191,751,761}] (by decide +kernel) ⟨hc1030,hc1031,hc1034,hc1035,hc1036,True.intro⟩

theorem hc1038 : searchClosed 22 11 {47,53,127,191,281}=true := by decide +kernel

theorem hc1039 : searchClosed 22 11 {47,53,127,191,281,1123}=true := by decide +kernel

theorem hc1040 : searchClosed 23 10 {47,53,127,191,281}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,281}) [{47,53,127,191,281},{47,53,127,191,281,1123}] (by decide +kernel) ⟨hc1038,hc1039,True.intro⟩

theorem hc1041 : searchClosed 24 9 {47,53,127,191,281}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,281}) [{47,53,127,191,281}] (by decide +kernel) ⟨hc1040,True.intro⟩

theorem hc1042 : searchClosed 23 10 {47,53,127,191,317}=true := by decide +kernel

theorem hc1043 : searchClosed 23 10 {47,53,127,191,317,751}=true := by decide +kernel

theorem hc1044 : searchClosed 24 9 {47,53,127,191,317}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,317}) [{47,53,127,191,317},{47,53,127,191,317,751}] (by decide +kernel) ⟨hc1042,hc1043,True.intro⟩

theorem hc1045 : searchClosed 22 11 {47,53,127,191,383}=true := by decide +kernel

theorem hc1046 : searchClosed 22 11 {47,53,127,191,383,1531}=true := by decide +kernel

theorem hc1047 : searchClosed 23 10 {47,53,127,191,383}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,383}) [{47,53,127,191,383},{47,53,127,191,383,1531}] (by decide +kernel) ⟨hc1045,hc1046,True.intro⟩

theorem hc1048 : searchClosed 22 11 {47,53,127,191,383,751}=true := by decide +kernel

theorem hc1049 : searchClosed 21 12 {47,53,127,191,383,751,1531}=true := by decide +kernel

theorem hc1050 : searchClosed 21 12 {47,53,127,191,383,751,1531,3061}=true := by decide +kernel

theorem hc1051 : searchClosed 21 12 {47,53,127,191,383,751,1531,3391}=true := by decide +kernel

theorem hc1052 : searchClosed 20 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121}=true := by decide +kernel

theorem hc1053 : searchClosed 20 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121,6781}=true := by decide +kernel

theorem hc1054 : searchClosed 20 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121,8191}=true := by decide +kernel

theorem hc1055 : searchClosed 20 13 {47,53,127,191,383,751,1531,3061,3391,6007,6781,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
