import SeedBudget.HalfTableParts.Part063

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1344 : searchClosed 21 12 {47,53,127,191,211,751}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,751}) [{47,53,127,191,211,751},{47,53,127,191,211,751,4583},{47,53,127,191,211,751,6007},{47,53,127,191,211,751,6143},{47,53,127,191,211,751,8191},{47,53,127,191,211,751,4583,6007},{47,53,127,191,211,751,4583,8191},{47,53,127,191,211,751,6007,6143},{47,53,127,191,211,751,6007,8191},{47,53,127,191,211,751,6143,8191},{47,53,127,191,211,751,4583,6007,8191},{47,53,127,191,211,751,6007,6143,8191}] (by decide +kernel) ⟨hc1332,hc1333,hc1334,hc1335,hc1336,hc1337,hc1338,hc1339,hc1340,hc1341,hc1342,hc1343,True.intro⟩

theorem hc1345 : searchClosed 21 12 {47,53,127,191,211,751,2531}=true := by decide +kernel

theorem hc1346 : searchClosed 22 11 {47,53,127,191,211,751}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,751}) [{47,53,127,191,211,751},{47,53,127,191,211,751,2531}] (by decide +kernel) ⟨hc1344,hc1345,True.intro⟩

theorem hc1347 : searchClosed 20 13 {47,53,127,191,211,751,1523}=true := by decide +kernel

theorem hc1348 : searchClosed 20 13 {47,53,127,191,211,751,1523,6007}=true := by decide +kernel

theorem hc1349 : searchClosed 20 13 {47,53,127,191,211,751,1523,6091}=true := by decide +kernel

theorem hc1350 : searchClosed 20 13 {47,53,127,191,211,751,1523,8191}=true := by decide +kernel

theorem hc1351 : searchClosed 20 13 {47,53,127,191,211,751,1523,6007,6091}=true := by decide +kernel

theorem hc1352 : searchClosed 20 13 {47,53,127,191,211,751,1523,6007,8191}=true := by decide +kernel

theorem hc1353 : searchClosed 20 13 {47,53,127,191,211,751,1523,6091,8191}=true := by decide +kernel

theorem hc1354 : searchClosed 20 13 {47,53,127,191,211,751,1523,6007,6091,8191}=true := by decide +kernel

theorem hc1355 : searchClosed 21 12 {47,53,127,191,211,751,1523}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,751,1523}) [{47,53,127,191,211,751,1523},{47,53,127,191,211,751,1523,6007},{47,53,127,191,211,751,1523,6091},{47,53,127,191,211,751,1523,8191},{47,53,127,191,211,751,1523,6007,6091},{47,53,127,191,211,751,1523,6007,8191},{47,53,127,191,211,751,1523,6091,8191},{47,53,127,191,211,751,1523,6007,6091,8191}] (by decide +kernel) ⟨hc1347,hc1348,hc1349,hc1350,hc1351,hc1352,hc1353,hc1354,True.intro⟩

theorem hc1356 : searchClosed 22 11 {47,53,127,191,211,751,1523}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,751,1523}) [{47,53,127,191,211,751,1523}] (by decide +kernel) ⟨hc1355,True.intro⟩

theorem hc1357 : searchClosed 23 10 {47,53,127,191,211,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,751}) [{47,53,127,191,211,751},{47,53,127,191,211,751,1523}] (by decide +kernel) ⟨hc1346,hc1356,True.intro⟩

theorem hc1358 : searchClosed 23 10 {47,53,127,191,211,761}=true := by decide +kernel

theorem hc1359 : searchClosed 22 11 {47,53,127,191,211,751,761}=true := by decide +kernel

theorem hc1360 : searchClosed 23 10 {47,53,127,191,211,751,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,751,761}) [{47,53,127,191,211,751,761}] (by decide +kernel) ⟨hc1359,True.intro⟩

theorem hc1361 : searchClosed 24 9 {47,53,127,191,211}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,211}) [{47,53,127,191,211},{47,53,127,191,211,563},{47,53,127,191,211,751},{47,53,127,191,211,761},{47,53,127,191,211,751,761}] (by decide +kernel) ⟨hc1327,hc1331,hc1357,hc1358,hc1360,True.intro⟩

theorem hc1362 : searchClosed 22 11 {47,53,127,191,211,281}=true := by decide +kernel

theorem hc1363 : searchClosed 21 12 {47,53,127,191,211,281,1123}=true := by decide +kernel

theorem hc1364 : searchClosed 22 11 {47,53,127,191,211,281,1123}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,281,1123}) [{47,53,127,191,211,281,1123}] (by decide +kernel) ⟨hc1363,True.intro⟩

theorem hc1365 : searchClosed 23 10 {47,53,127,191,211,281}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,281}) [{47,53,127,191,211,281},{47,53,127,191,211,281,1123}] (by decide +kernel) ⟨hc1362,hc1364,True.intro⟩

theorem hc1366 : searchClosed 24 9 {47,53,127,191,211,281}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,211,281}) [{47,53,127,191,211,281}] (by decide +kernel) ⟨hc1365,True.intro⟩

theorem hc1367 : searchClosed 22 11 {47,53,127,191,211,383}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
