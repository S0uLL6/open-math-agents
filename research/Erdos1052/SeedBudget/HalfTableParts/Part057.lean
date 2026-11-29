import SeedBudget.HalfTableParts.Part056

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1200 : searchClosed 20 13 {47,53,127,211,383,421,751,5051,6007}=true := by decide +kernel

theorem hc1201 : searchClosed 20 13 {47,53,127,211,383,421,751,5051,8191}=true := by decide +kernel

theorem hc1202 : searchClosed 20 13 {47,53,127,211,383,421,751,6007,6143}=true := by decide +kernel

theorem hc1203 : searchClosed 20 13 {47,53,127,211,383,421,751,6007,8191}=true := by decide +kernel

theorem hc1204 : searchClosed 20 13 {47,53,127,211,383,421,751,6143,8191}=true := by decide +kernel

theorem hc1205 : searchClosed 20 13 {47,53,127,211,383,421,751,5051,6007,8191}=true := by decide +kernel

theorem hc1206 : searchClosed 20 13 {47,53,127,211,383,421,751,6007,6143,8191}=true := by decide +kernel

theorem hc1207 : searchClosed 21 12 {47,53,127,211,383,421,751}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,383,421,751}) [{47,53,127,211,383,421,751},{47,53,127,211,383,421,751,5051},{47,53,127,211,383,421,751,6007},{47,53,127,211,383,421,751,6143},{47,53,127,211,383,421,751,8191},{47,53,127,211,383,421,751,5051,6007},{47,53,127,211,383,421,751,5051,8191},{47,53,127,211,383,421,751,6007,6143},{47,53,127,211,383,421,751,6007,8191},{47,53,127,211,383,421,751,6143,8191},{47,53,127,211,383,421,751,5051,6007,8191},{47,53,127,211,383,421,751,6007,6143,8191}] (by decide +kernel) ⟨hc1195,hc1196,hc1197,hc1198,hc1199,hc1200,hc1201,hc1202,hc1203,hc1204,hc1205,hc1206,True.intro⟩

theorem hc1208 : searchClosed 21 12 {47,53,127,211,383,421,751,2297}=true := by decide +kernel

theorem hc1209 : searchClosed 22 11 {47,53,127,211,383,421,751}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,421,751}) [{47,53,127,211,383,421,751},{47,53,127,211,383,421,751,2297}] (by decide +kernel) ⟨hc1207,hc1208,True.intro⟩

theorem hc1210 : searchClosed 20 13 {47,53,127,211,383,421,751,1523}=true := by decide +kernel

theorem hc1211 : searchClosed 20 13 {47,53,127,211,383,421,751,1523,6007}=true := by decide +kernel

theorem hc1212 : searchClosed 20 13 {47,53,127,211,383,421,751,1523,6091}=true := by decide +kernel

theorem hc1213 : searchClosed 20 13 {47,53,127,211,383,421,751,1523,8191}=true := by decide +kernel

theorem hc1214 : searchClosed 20 13 {47,53,127,211,383,421,751,1523,6007,6091}=true := by decide +kernel

theorem hc1215 : searchClosed 20 13 {47,53,127,211,383,421,751,1523,6007,8191}=true := by decide +kernel

theorem hc1216 : searchClosed 20 13 {47,53,127,211,383,421,751,1523,6091,8191}=true := by decide +kernel

theorem hc1217 : searchClosed 20 13 {47,53,127,211,383,421,751,1523,6007,6091,8191}=true := by decide +kernel

theorem hc1218 : searchClosed 21 12 {47,53,127,211,383,421,751,1523}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,383,421,751,1523}) [{47,53,127,211,383,421,751,1523},{47,53,127,211,383,421,751,1523,6007},{47,53,127,211,383,421,751,1523,6091},{47,53,127,211,383,421,751,1523,8191},{47,53,127,211,383,421,751,1523,6007,6091},{47,53,127,211,383,421,751,1523,6007,8191},{47,53,127,211,383,421,751,1523,6091,8191},{47,53,127,211,383,421,751,1523,6007,6091,8191}] (by decide +kernel) ⟨hc1210,hc1211,hc1212,hc1213,hc1214,hc1215,hc1216,hc1217,True.intro⟩

theorem hc1219 : searchClosed 22 11 {47,53,127,211,383,421,751,1523}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,383,421,751,1523}) [{47,53,127,211,383,421,751,1523}] (by decide +kernel) ⟨hc1218,True.intro⟩

theorem hc1220 : searchClosed 20 13 {47,53,127,211,383,421,751,1531}=true := by decide +kernel

theorem hc1221 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,5051}=true := by decide +kernel

theorem hc1222 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,6007}=true := by decide +kernel

theorem hc1223 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,6143}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
