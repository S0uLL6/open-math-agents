import SeedBudget.HalfTableParts.Part055

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1176 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061,6091}=true := by decide +kernel

theorem hc1177 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061,6121}=true := by decide +kernel

theorem hc1178 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061,8191}=true := by decide +kernel

theorem hc1179 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc1180 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc1181 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1182 : searchClosed 20 13 {47,53,127,211,383,421,1523,1531,3061,6091,6121,8191}=true := by decide +kernel

theorem hc1183 : searchClosed 21 12 {47,53,127,211,383,421,1523,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,383,421,1523,1531,3061}) [{47,53,127,211,383,421,1523,1531,3061},{47,53,127,211,383,421,1523,1531,3061,6091},{47,53,127,211,383,421,1523,1531,3061,6121},{47,53,127,211,383,421,1523,1531,3061,8191},{47,53,127,211,383,421,1523,1531,3061,6091,6121},{47,53,127,211,383,421,1523,1531,3061,6091,8191},{47,53,127,211,383,421,1523,1531,3061,6121,8191},{47,53,127,211,383,421,1523,1531,3061,6091,6121,8191}] (by decide +kernel) ⟨hc1175,hc1176,hc1177,hc1178,hc1179,hc1180,hc1181,hc1182,True.intro⟩

theorem hc1184 : searchClosed 22 11 {47,53,127,211,383,421,1523,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,421,1523,1531}) [{47,53,127,211,383,421,1523,1531},{47,53,127,211,383,421,1523,1531,3061}] (by decide +kernel) ⟨hc1174,hc1183,True.intro⟩

theorem hc1185 : searchClosed 23 10 {47,53,127,211,383,421}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,383,421}) [{47,53,127,211,383,421},{47,53,127,211,383,421,1523},{47,53,127,211,383,421,1531},{47,53,127,211,383,421,1523,1531}] (by decide +kernel) ⟨hc1158,hc1159,hc1173,hc1184,True.intro⟩

theorem hc1186 : searchClosed 21 12 {47,53,127,211,383,421,563}=true := by decide +kernel

theorem hc1187 : searchClosed 21 12 {47,53,127,211,383,421,563,2251}=true := by decide +kernel

theorem hc1188 : searchClosed 22 11 {47,53,127,211,383,421,563}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,421,563}) [{47,53,127,211,383,421,563},{47,53,127,211,383,421,563,2251}] (by decide +kernel) ⟨hc1186,hc1187,True.intro⟩

theorem hc1189 : searchClosed 21 12 {47,53,127,211,383,421,563,1531}=true := by decide +kernel

theorem hc1190 : searchClosed 21 12 {47,53,127,211,383,421,563,1531,2251}=true := by decide +kernel

theorem hc1191 : searchClosed 21 12 {47,53,127,211,383,421,563,1531,3061}=true := by decide +kernel

theorem hc1192 : searchClosed 21 12 {47,53,127,211,383,421,563,1531,2251,3061}=true := by decide +kernel

theorem hc1193 : searchClosed 22 11 {47,53,127,211,383,421,563,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,421,563,1531}) [{47,53,127,211,383,421,563,1531},{47,53,127,211,383,421,563,1531,2251},{47,53,127,211,383,421,563,1531,3061},{47,53,127,211,383,421,563,1531,2251,3061}] (by decide +kernel) ⟨hc1189,hc1190,hc1191,hc1192,True.intro⟩

theorem hc1194 : searchClosed 23 10 {47,53,127,211,383,421,563}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,383,421,563}) [{47,53,127,211,383,421,563},{47,53,127,211,383,421,563,1531}] (by decide +kernel) ⟨hc1188,hc1193,True.intro⟩

theorem hc1195 : searchClosed 20 13 {47,53,127,211,383,421,751}=true := by decide +kernel

theorem hc1196 : searchClosed 20 13 {47,53,127,211,383,421,751,5051}=true := by decide +kernel

theorem hc1197 : searchClosed 20 13 {47,53,127,211,383,421,751,6007}=true := by decide +kernel

theorem hc1198 : searchClosed 20 13 {47,53,127,211,383,421,751,6143}=true := by decide +kernel

theorem hc1199 : searchClosed 20 13 {47,53,127,211,383,421,751,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
