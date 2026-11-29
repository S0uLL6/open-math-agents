import SeedBudget.SevenTableParts.Part0059

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1092 : searchClosed 50 11 {47,71,127,191,283,383,563,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,283,383,563,761,1531}) [{47,71,127,191,283,383,563,761,1531},{47,71,127,191,283,383,563,761,1531,2251},{47,71,127,191,283,383,563,761,1531,3061},{47,71,127,191,283,383,563,761,1531,2251,3061}] (by decide +kernel) ⟨hc1088,hc1089,hc1090,hc1091,True.intro⟩

theorem hc1093 : searchClosed 51 10 {47,71,127,191,283,383,563,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,383,563,761}) [{47,71,127,191,283,383,563,761},{47,71,127,191,283,383,563,761,1531}] (by decide +kernel) ⟨hc1087,hc1092,True.intro⟩

theorem hc1094 : searchClosed 50 11 {47,71,127,191,283,383,751,761}=true := by decide +kernel

theorem hc1095 : searchClosed 49 12 {47,71,127,191,283,383,751,761,1531}=true := by decide +kernel

theorem hc1096 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,3061,4583,6007,6121}=true := by decide +kernel

theorem hc1097 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,3061,4583,6007,8191}=true := by decide +kernel

theorem hc1098 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,3061,4583,6121,8191}=true := by decide +kernel

theorem hc1099 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,3061,6007,6121,6143}=true := by decide +kernel

theorem hc1100 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,3061,4583,6007,6121,8191}=true := by decide +kernel

theorem hc1101 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,3061,6007,6121,6143,8191}=true := by decide +kernel

theorem hc1102 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,3061,6007,6121,6791,8191}=true := by decide +kernel

theorem hc1103 : searchClosed 49 12 {47,71,127,191,283,383,751,761,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,71,127,191,283,383,751,761,1531,3061}) [{47,71,127,191,283,383,751,761,1531,3061,4583,6007,6121},{47,71,127,191,283,383,751,761,1531,3061,4583,6007,8191},{47,71,127,191,283,383,751,761,1531,3061,4583,6121,8191},{47,71,127,191,283,383,751,761,1531,3061,6007,6121,6143},{47,71,127,191,283,383,751,761,1531,3061,4583,6007,6121,8191},{47,71,127,191,283,383,751,761,1531,3061,6007,6121,6143,8191},{47,71,127,191,283,383,751,761,1531,3061,6007,6121,6791,8191}] (by decide +kernel) ⟨hc1096,hc1097,hc1098,hc1099,hc1100,hc1101,hc1102,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
