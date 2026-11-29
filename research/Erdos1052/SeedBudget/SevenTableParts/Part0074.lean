import SeedBudget.SevenTableParts.Part0073

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1272 : searchClosed 50 11 {47,107,127,281,1123,1523}=true := by decide +kernel

theorem hc1273 : searchClosed 50 11 {47,107,127,281,1283,1523}=true := by decide +kernel

theorem hc1274 : searchClosed 50 11 {47,107,127,281,1123,1283,1523}=true := by decide +kernel

theorem hc1275 : searchClosed 51 10 {47,107,127,281}=true := close_split (k:=50) (L:=10) (P:={47,107,127,281}) [{47,107,127,281},{47,107,127,281,1123},{47,107,127,281,1151},{47,107,127,281,1283},{47,107,127,281,1523},{47,107,127,281,1123,1151},{47,107,127,281,1123,1283},{47,107,127,281,1123,1523},{47,107,127,281,1283,1523},{47,107,127,281,1123,1283,1523}] (by decide +kernel) ⟨hc1265,hc1266,hc1267,hc1268,hc1269,hc1270,hc1271,hc1272,hc1273,hc1274,True.intro⟩

theorem hc1276 : searchClosed 51 10 {47,107,127,281,641}=true := by decide +kernel

theorem hc1277 : searchClosed 51 10 {47,107,127,281,761}=true := by decide +kernel

theorem hc1278 : searchClosed 51 10 {47,107,127,281,641,761}=true := by decide +kernel

theorem hc1279 : searchClosed 52 9 {47,107,127,281}=true := close_split (k:=51) (L:=9) (P:={47,107,127,281}) [{47,107,127,281},{47,107,127,281,641},{47,107,127,281,761},{47,107,127,281,641,761}] (by decide +kernel) ⟨hc1275,hc1276,hc1277,hc1278,True.intro⟩

theorem hc1280 : searchClosed 50 11 {47,107,127,383}=true := by decide +kernel

theorem hc1281 : searchClosed 50 11 {47,107,127,383,1151}=true := by decide +kernel

theorem hc1282 : searchClosed 50 11 {47,107,127,383,1283}=true := by decide +kernel

theorem hc1283 : searchClosed 50 11 {47,107,127,383,1523}=true := by decide +kernel

theorem hc1284 : searchClosed 50 11 {47,107,127,383,1531}=true := by decide +kernel

theorem hc1285 : searchClosed 50 11 {47,107,127,383,1151,1531}=true := by decide +kernel

theorem hc1286 : searchClosed 50 11 {47,107,127,383,1283,1523}=true := by decide +kernel

theorem hc1287 : searchClosed 50 11 {47,107,127,383,1283,1531}=true := by decide +kernel

theorem hc1288 : searchClosed 50 11 {47,107,127,383,1523,1531}=true := by decide +kernel

theorem hc1289 : searchClosed 50 11 {47,107,127,383,1283,1523,1531}=true := by decide +kernel

theorem hc1290 : searchClosed 51 10 {47,107,127,383}=true := close_split (k:=50) (L:=10) (P:={47,107,127,383}) [{47,107,127,383},{47,107,127,383,1151},{47,107,127,383,1283},{47,107,127,383,1523},{47,107,127,383,1531},{47,107,127,383,1151,1531},{47,107,127,383,1283,1523},{47,107,127,383,1283,1531},{47,107,127,383,1523,1531},{47,107,127,383,1283,1523,1531}] (by decide +kernel) ⟨hc1280,hc1281,hc1282,hc1283,hc1284,hc1285,hc1286,hc1287,hc1288,hc1289,True.intro⟩

theorem hc1291 : searchClosed 51 10 {47,107,127,383,563}=true := by decide +kernel

theorem hc1292 : searchClosed 51 10 {47,107,127,383,641}=true := by decide +kernel

theorem hc1293 : searchClosed 50 11 {47,107,127,383,751}=true := by decide +kernel

theorem hc1294 : searchClosed 50 11 {47,107,127,383,751,1151}=true := by decide +kernel

theorem hc1295 : searchClosed 50 11 {47,107,127,383,751,1283}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
