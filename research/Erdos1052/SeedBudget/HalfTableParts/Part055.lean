import SeedBudget.HalfTableParts.Part054

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1152 : searchClosed 22 11 {47,53,127,211,281,421,1123,1523}=true := by decide +kernel

theorem hc1153 : searchClosed 23 10 {47,53,127,211,281,421}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,281,421}) [{47,53,127,211,281,421},{47,53,127,211,281,421,1123},{47,53,127,211,281,421,1523},{47,53,127,211,281,421,1123,1523}] (by decide +kernel) ⟨hc1140,hc1150,hc1151,hc1152,True.intro⟩

theorem hc1154 : searchClosed 22 11 {47,53,127,211,281,421,761}=true := by decide +kernel

theorem hc1155 : searchClosed 22 11 {47,53,127,211,281,421,761,1123}=true := by decide +kernel

theorem hc1156 : searchClosed 23 10 {47,53,127,211,281,421,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,281,421,761}) [{47,53,127,211,281,421,761},{47,53,127,211,281,421,761,1123}] (by decide +kernel) ⟨hc1154,hc1155,True.intro⟩

theorem hc1157 : searchClosed 24 9 {47,53,127,211,281,421}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211,281,421}) [{47,53,127,211,281,421},{47,53,127,211,281,421,761}] (by decide +kernel) ⟨hc1153,hc1156,True.intro⟩

theorem hc1158 : searchClosed 22 11 {47,53,127,211,383,421}=true := by decide +kernel

theorem hc1159 : searchClosed 22 11 {47,53,127,211,383,421,1523}=true := by decide +kernel

theorem hc1160 : searchClosed 21 12 {47,53,127,211,383,421,1531}=true := by decide +kernel

theorem hc1161 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,5051}=true := by decide +kernel

theorem hc1162 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,6121}=true := by decide +kernel

theorem hc1163 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,6143}=true := by decide +kernel

theorem hc1164 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,8191}=true := by decide +kernel

theorem hc1165 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,5051,6121}=true := by decide +kernel

theorem hc1166 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,5051,8191}=true := by decide +kernel

theorem hc1167 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,6121,6143}=true := by decide +kernel

theorem hc1168 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1169 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,6143,8191}=true := by decide +kernel

theorem hc1170 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,5051,6121,8191}=true := by decide +kernel

theorem hc1171 : searchClosed 20 13 {47,53,127,211,383,421,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc1172 : searchClosed 21 12 {47,53,127,211,383,421,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,383,421,1531,3061}) [{47,53,127,211,383,421,1531,3061,5051},{47,53,127,211,383,421,1531,3061,6121},{47,53,127,211,383,421,1531,3061,6143},{47,53,127,211,383,421,1531,3061,8191},{47,53,127,211,383,421,1531,3061,5051,6121},{47,53,127,211,383,421,1531,3061,5051,8191},{47,53,127,211,383,421,1531,3061,6121,6143},{47,53,127,211,383,421,1531,3061,6121,8191},{47,53,127,211,383,421,1531,3061,6143,8191},{47,53,127,211,383,421,1531,3061,5051,6121,8191},{47,53,127,211,383,421,1531,3061,6121,6143,8191}] (by decide +kernel) ⟨hc1161,hc1162,hc1163,hc1164,hc1165,hc1166,hc1167,hc1168,hc1169,hc1170,hc1171,True.intro⟩

theorem hc1173 : searchClosed 22 11 {47,53,127,211,383,421,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,421,1531}) [{47,53,127,211,383,421,1531},{47,53,127,211,383,421,1531,3061}] (by decide +kernel) ⟨hc1160,hc1172,True.intro⟩

theorem hc1174 : searchClosed 21 12 {47,53,127,211,383,421,1523,1531}=true := by decide +kernel

theorem hc1175 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
