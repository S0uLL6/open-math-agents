import SeedBudget.SevenTableParts.Part0060

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1104 : searchClosed 50 11 {47,71,127,191,283,383,751,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,283,383,751,761,1531}) [{47,71,127,191,283,383,751,761,1531},{47,71,127,191,283,383,751,761,1531,3061}] (by decide +kernel) ⟨hc1095,hc1103,True.intro⟩

theorem hc1105 : searchClosed 50 11 {47,71,127,191,283,383,751,761,1697}=true := by decide +kernel

theorem hc1106 : searchClosed 49 12 {47,71,127,191,283,383,751,761,1531,1697}=true := by decide +kernel

theorem hc1107 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061}=true := by decide +kernel

theorem hc1108 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061,6007}=true := by decide +kernel

theorem hc1109 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061,6121}=true := by decide +kernel

theorem hc1110 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061,8191}=true := by decide +kernel

theorem hc1111 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061,6007,6121}=true := by decide +kernel

theorem hc1112 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061,6007,8191}=true := by decide +kernel

theorem hc1113 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061,6121,8191}=true := by decide +kernel

theorem hc1114 : searchClosed 48 13 {47,71,127,191,283,383,751,761,1531,1697,3061,6007,6121,8191}=true := by decide +kernel

theorem hc1115 : searchClosed 49 12 {47,71,127,191,283,383,751,761,1531,1697,3061}=true := close_split (k:=48) (L:=12) (P:={47,71,127,191,283,383,751,761,1531,1697,3061}) [{47,71,127,191,283,383,751,761,1531,1697,3061},{47,71,127,191,283,383,751,761,1531,1697,3061,6007},{47,71,127,191,283,383,751,761,1531,1697,3061,6121},{47,71,127,191,283,383,751,761,1531,1697,3061,8191},{47,71,127,191,283,383,751,761,1531,1697,3061,6007,6121},{47,71,127,191,283,383,751,761,1531,1697,3061,6007,8191},{47,71,127,191,283,383,751,761,1531,1697,3061,6121,8191},{47,71,127,191,283,383,751,761,1531,1697,3061,6007,6121,8191}] (by decide +kernel) ⟨hc1107,hc1108,hc1109,hc1110,hc1111,hc1112,hc1113,hc1114,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
