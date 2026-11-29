import SeedBudget.HalfTableParts.Part061

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1308 : searchClosed 21 12 {47,53,127,211,281,383,421,1531}=true := by decide +kernel

theorem hc1309 : searchClosed 20 13 {47,53,127,211,281,383,421,1531,3061}=true := by decide +kernel

theorem hc1310 : searchClosed 20 13 {47,53,127,211,281,383,421,1531,3061,6121}=true := by decide +kernel

theorem hc1311 : searchClosed 20 13 {47,53,127,211,281,383,421,1531,3061,8191}=true := by decide +kernel

theorem hc1312 : searchClosed 20 13 {47,53,127,211,281,383,421,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1313 : searchClosed 21 12 {47,53,127,211,281,383,421,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,281,383,421,1531,3061}) [{47,53,127,211,281,383,421,1531,3061},{47,53,127,211,281,383,421,1531,3061,6121},{47,53,127,211,281,383,421,1531,3061,8191},{47,53,127,211,281,383,421,1531,3061,6121,8191}] (by decide +kernel) ⟨hc1309,hc1310,hc1311,hc1312,True.intro⟩

theorem hc1314 : searchClosed 22 11 {47,53,127,211,281,383,421,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,281,383,421,1531}) [{47,53,127,211,281,383,421,1531},{47,53,127,211,281,383,421,1531,3061}] (by decide +kernel) ⟨hc1308,hc1313,True.intro⟩

theorem hc1315 : searchClosed 21 12 {47,53,127,211,281,383,421,1123,1531}=true := by decide +kernel

theorem hc1316 : searchClosed 20 13 {47,53,127,211,281,383,421,1123,1531,3061}=true := by decide +kernel

theorem hc1317 : searchClosed 20 13 {47,53,127,211,281,383,421,1123,1531,3061,6121}=true := by decide +kernel

theorem hc1318 : searchClosed 20 13 {47,53,127,211,281,383,421,1123,1531,3061,8191}=true := by decide +kernel

theorem hc1319 : searchClosed 20 13 {47,53,127,211,281,383,421,1123,1531,3061,6121,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
