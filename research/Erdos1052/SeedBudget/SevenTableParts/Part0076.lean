import SeedBudget.SevenTableParts.Part0075

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1320 : searchClosed 50 11 {47,107,127,281,383,1123,1531}=true := by decide +kernel

theorem hc1321 : searchClosed 50 11 {47,107,127,281,383,1283,1531}=true := by decide +kernel

theorem hc1322 : searchClosed 50 11 {47,107,127,281,383,1523,1531}=true := by decide +kernel

theorem hc1323 : searchClosed 50 11 {47,107,127,281,383,1123,1283,1531}=true := by decide +kernel

theorem hc1324 : searchClosed 50 11 {47,107,127,281,383,1123,1523,1531}=true := by decide +kernel

theorem hc1325 : searchClosed 51 10 {47,107,127,281,383}=true := close_split (k:=50) (L:=10) (P:={47,107,127,281,383}) [{47,107,127,281,383},{47,107,127,281,383,1123},{47,107,127,281,383,1283},{47,107,127,281,383,1523},{47,107,127,281,383,1531},{47,107,127,281,383,1123,1283},{47,107,127,281,383,1123,1523},{47,107,127,281,383,1123,1531},{47,107,127,281,383,1283,1531},{47,107,127,281,383,1523,1531},{47,107,127,281,383,1123,1283,1531},{47,107,127,281,383,1123,1523,1531}] (by decide +kernel) ⟨hc1313,hc1314,hc1315,hc1316,hc1317,hc1318,hc1319,hc1320,hc1321,hc1322,hc1323,hc1324,True.intro⟩

theorem hc1326 : searchClosed 51 10 {47,107,127,281,383,641}=true := by decide +kernel

theorem hc1327 : searchClosed 51 10 {47,107,127,281,383,761}=true := by decide +kernel

theorem hc1328 : searchClosed 52 9 {47,107,127,281,383}=true := close_split (k:=51) (L:=9) (P:={47,107,127,281,383}) [{47,107,127,281,383},{47,107,127,281,383,641},{47,107,127,281,383,761}] (by decide +kernel) ⟨hc1325,hc1326,hc1327,True.intro⟩

theorem hc1329 : searchClosed 53 8 {47,107,127}=true := close_split (k:=52) (L:=8) (P:={47,107,127}) [{47,107,127},{47,107,127,281},{47,107,127,383},{47,107,127,431},{47,107,127,281,383}] (by decide +kernel) ⟨hc1264,hc1279,hc1311,hc1312,hc1328,True.intro⟩

theorem hc1330 : searchClosed 51 10 {47,107,127,191}=true := by decide +kernel

theorem hc1331 : searchClosed 51 10 {47,107,127,191,563}=true := by decide +kernel

theorem hc1332 : searchClosed 51 10 {47,107,127,191,641}=true := by decide +kernel

theorem hc1333 : searchClosed 51 10 {47,107,127,191,751}=true := by decide +kernel

theorem hc1334 : searchClosed 51 10 {47,107,127,191,761}=true := by decide +kernel

theorem hc1335 : searchClosed 51 10 {47,107,127,191,563,641}=true := by decide +kernel

theorem hc1336 : searchClosed 51 10 {47,107,127,191,563,761}=true := by decide +kernel

theorem hc1337 : searchClosed 51 10 {47,107,127,191,641,751}=true := by decide +kernel

theorem hc1338 : searchClosed 51 10 {47,107,127,191,641,761}=true := by decide +kernel

theorem hc1339 : searchClosed 51 10 {47,107,127,191,751,761}=true := by decide +kernel

theorem hc1340 : searchClosed 51 10 {47,107,127,191,641,751,761}=true := by decide +kernel

theorem hc1341 : searchClosed 52 9 {47,107,127,191}=true := close_split (k:=51) (L:=9) (P:={47,107,127,191}) [{47,107,127,191},{47,107,127,191,563},{47,107,127,191,641},{47,107,127,191,751},{47,107,127,191,761},{47,107,127,191,563,641},{47,107,127,191,563,761},{47,107,127,191,641,751},{47,107,127,191,641,761},{47,107,127,191,751,761},{47,107,127,191,641,751,761}] (by decide +kernel) ⟨hc1330,hc1331,hc1332,hc1333,hc1334,hc1335,hc1336,hc1337,hc1338,hc1339,hc1340,True.intro⟩

theorem hc1342 : searchClosed 51 10 {47,107,127,191,281}=true := by decide +kernel

theorem hc1343 : searchClosed 51 10 {47,107,127,191,281,641}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
