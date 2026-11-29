import SeedBudget.HalfTableParts.Part057

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1224 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,8191}=true := by decide +kernel

theorem hc1225 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,5051,6007}=true := by decide +kernel

theorem hc1226 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,5051,8191}=true := by decide +kernel

theorem hc1227 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,6007,6143}=true := by decide +kernel

theorem hc1228 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,6007,8191}=true := by decide +kernel

theorem hc1229 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,6143,8191}=true := by decide +kernel

theorem hc1230 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,5051,6007,8191}=true := by decide +kernel

theorem hc1231 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,6007,6143,8191}=true := by decide +kernel

theorem hc1232 : searchClosed 21 12 {47,53,127,211,383,421,751,1531}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,383,421,751,1531}) [{47,53,127,211,383,421,751,1531},{47,53,127,211,383,421,751,1531,5051},{47,53,127,211,383,421,751,1531,6007},{47,53,127,211,383,421,751,1531,6143},{47,53,127,211,383,421,751,1531,8191},{47,53,127,211,383,421,751,1531,5051,6007},{47,53,127,211,383,421,751,1531,5051,8191},{47,53,127,211,383,421,751,1531,6007,6143},{47,53,127,211,383,421,751,1531,6007,8191},{47,53,127,211,383,421,751,1531,6143,8191},{47,53,127,211,383,421,751,1531,5051,6007,8191},{47,53,127,211,383,421,751,1531,6007,6143,8191}] (by decide +kernel) ⟨hc1220,hc1221,hc1222,hc1223,hc1224,hc1225,hc1226,hc1227,hc1228,hc1229,hc1230,hc1231,True.intro⟩

theorem hc1233 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061}=true := by decide +kernel

theorem hc1234 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,5051}=true := by decide +kernel

theorem hc1235 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6007}=true := by decide +kernel

theorem hc1236 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6121}=true := by decide +kernel

theorem hc1237 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6143}=true := by decide +kernel

theorem hc1238 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,8191}=true := by decide +kernel

theorem hc1239 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,5051,6007}=true := by decide +kernel

theorem hc1240 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,5051,6121}=true := by decide +kernel

theorem hc1241 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,5051,8191}=true := by decide +kernel

theorem hc1242 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1243 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6007,6143}=true := by decide +kernel

theorem hc1244 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1245 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6121,6143}=true := by decide +kernel

theorem hc1246 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1247 : searchClosed 20 13 {47,53,127,211,383,421,751,1531,3061,6143,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
