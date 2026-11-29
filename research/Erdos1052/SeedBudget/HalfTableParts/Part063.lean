import SeedBudget.HalfTableParts.Part062

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1320 : searchClosed 21 12 {47,53,127,211,281,383,421,1123,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,281,383,421,1123,1531,3061}) [{47,53,127,211,281,383,421,1123,1531,3061},{47,53,127,211,281,383,421,1123,1531,3061,6121},{47,53,127,211,281,383,421,1123,1531,3061,8191},{47,53,127,211,281,383,421,1123,1531,3061,6121,8191}] (by decide +kernel) ⟨hc1316,hc1317,hc1318,hc1319,True.intro⟩

theorem hc1321 : searchClosed 22 11 {47,53,127,211,281,383,421,1123,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,281,383,421,1123,1531}) [{47,53,127,211,281,383,421,1123,1531},{47,53,127,211,281,383,421,1123,1531,3061}] (by decide +kernel) ⟨hc1315,hc1320,True.intro⟩

theorem hc1322 : searchClosed 23 10 {47,53,127,211,281,383,421}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,281,383,421}) [{47,53,127,211,281,383,421},{47,53,127,211,281,383,421,1123},{47,53,127,211,281,383,421,1531},{47,53,127,211,281,383,421,1123,1531}] (by decide +kernel) ⟨hc1306,hc1307,hc1314,hc1321,True.intro⟩

theorem hc1323 : searchClosed 24 9 {47,53,127,211,281,383,421}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211,281,383,421}) [{47,53,127,211,281,383,421}] (by decide +kernel) ⟨hc1322,True.intro⟩

theorem hc1324 : searchClosed 25 8 {47,53,127,211}=true := close_split (k:=24) (L:=8) (P:={47,53,127,211}) [{47,53,127,211},{47,53,127,211,281},{47,53,127,211,383},{47,53,127,211,421},{47,53,127,211,281,383},{47,53,127,211,281,421},{47,53,127,211,383,421},{47,53,127,211,281,383,421}] (by decide +kernel) ⟨hc1077,hc1084,hc1112,hc1127,hc1137,hc1157,hc1305,hc1323,True.intro⟩

theorem hc1325 : searchClosed 22 11 {47,53,127,191,211}=true := by decide +kernel

theorem hc1326 : searchClosed 22 11 {47,53,127,191,211,1523}=true := by decide +kernel

theorem hc1327 : searchClosed 23 10 {47,53,127,191,211}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211}) [{47,53,127,191,211},{47,53,127,191,211,1523}] (by decide +kernel) ⟨hc1325,hc1326,True.intro⟩

theorem hc1328 : searchClosed 21 12 {47,53,127,191,211,563}=true := by decide +kernel

theorem hc1329 : searchClosed 21 12 {47,53,127,191,211,563,2251}=true := by decide +kernel

theorem hc1330 : searchClosed 22 11 {47,53,127,191,211,563}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,563}) [{47,53,127,191,211,563},{47,53,127,191,211,563,2251}] (by decide +kernel) ⟨hc1328,hc1329,True.intro⟩

theorem hc1331 : searchClosed 23 10 {47,53,127,191,211,563}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,563}) [{47,53,127,191,211,563}] (by decide +kernel) ⟨hc1330,True.intro⟩

theorem hc1332 : searchClosed 20 13 {47,53,127,191,211,751}=true := by decide +kernel

theorem hc1333 : searchClosed 20 13 {47,53,127,191,211,751,4583}=true := by decide +kernel

theorem hc1334 : searchClosed 20 13 {47,53,127,191,211,751,6007}=true := by decide +kernel

theorem hc1335 : searchClosed 20 13 {47,53,127,191,211,751,6143}=true := by decide +kernel

theorem hc1336 : searchClosed 20 13 {47,53,127,191,211,751,8191}=true := by decide +kernel

theorem hc1337 : searchClosed 20 13 {47,53,127,191,211,751,4583,6007}=true := by decide +kernel

theorem hc1338 : searchClosed 20 13 {47,53,127,191,211,751,4583,8191}=true := by decide +kernel

theorem hc1339 : searchClosed 20 13 {47,53,127,191,211,751,6007,6143}=true := by decide +kernel

theorem hc1340 : searchClosed 20 13 {47,53,127,191,211,751,6007,8191}=true := by decide +kernel

theorem hc1341 : searchClosed 20 13 {47,53,127,191,211,751,6143,8191}=true := by decide +kernel

theorem hc1342 : searchClosed 20 13 {47,53,127,191,211,751,4583,6007,8191}=true := by decide +kernel

theorem hc1343 : searchClosed 20 13 {47,53,127,191,211,751,6007,6143,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
