import SeedBudget.SevenTableParts.Part0074

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1296 : searchClosed 50 11 {47,107,127,383,751,1523}=true := by decide +kernel

theorem hc1297 : searchClosed 50 11 {47,107,127,383,751,1531}=true := by decide +kernel

theorem hc1298 : searchClosed 50 11 {47,107,127,383,751,1151,1531}=true := by decide +kernel

theorem hc1299 : searchClosed 50 11 {47,107,127,383,751,1283,1523}=true := by decide +kernel

theorem hc1300 : searchClosed 50 11 {47,107,127,383,751,1283,1531}=true := by decide +kernel

theorem hc1301 : searchClosed 50 11 {47,107,127,383,751,1523,1531}=true := by decide +kernel

theorem hc1302 : searchClosed 50 11 {47,107,127,383,751,1283,1523,1531}=true := by decide +kernel

theorem hc1303 : searchClosed 51 10 {47,107,127,383,751}=true := close_split (k:=50) (L:=10) (P:={47,107,127,383,751}) [{47,107,127,383,751},{47,107,127,383,751,1151},{47,107,127,383,751,1283},{47,107,127,383,751,1523},{47,107,127,383,751,1531},{47,107,127,383,751,1151,1531},{47,107,127,383,751,1283,1523},{47,107,127,383,751,1283,1531},{47,107,127,383,751,1523,1531},{47,107,127,383,751,1283,1523,1531}] (by decide +kernel) ⟨hc1293,hc1294,hc1295,hc1296,hc1297,hc1298,hc1299,hc1300,hc1301,hc1302,True.intro⟩

theorem hc1304 : searchClosed 51 10 {47,107,127,383,761}=true := by decide +kernel

theorem hc1305 : searchClosed 51 10 {47,107,127,383,563,641}=true := by decide +kernel

theorem hc1306 : searchClosed 51 10 {47,107,127,383,563,761}=true := by decide +kernel

theorem hc1307 : searchClosed 51 10 {47,107,127,383,641,751}=true := by decide +kernel

theorem hc1308 : searchClosed 51 10 {47,107,127,383,641,761}=true := by decide +kernel

theorem hc1309 : searchClosed 51 10 {47,107,127,383,751,761}=true := by decide +kernel

theorem hc1310 : searchClosed 51 10 {47,107,127,383,641,751,761}=true := by decide +kernel

theorem hc1311 : searchClosed 52 9 {47,107,127,383}=true := close_split (k:=51) (L:=9) (P:={47,107,127,383}) [{47,107,127,383},{47,107,127,383,563},{47,107,127,383,641},{47,107,127,383,751},{47,107,127,383,761},{47,107,127,383,563,641},{47,107,127,383,563,761},{47,107,127,383,641,751},{47,107,127,383,641,761},{47,107,127,383,751,761},{47,107,127,383,641,751,761}] (by decide +kernel) ⟨hc1290,hc1291,hc1292,hc1303,hc1304,hc1305,hc1306,hc1307,hc1308,hc1309,hc1310,True.intro⟩

theorem hc1312 : searchClosed 52 9 {47,107,127,431}=true := by decide +kernel

theorem hc1313 : searchClosed 50 11 {47,107,127,281,383}=true := by decide +kernel

theorem hc1314 : searchClosed 50 11 {47,107,127,281,383,1123}=true := by decide +kernel

theorem hc1315 : searchClosed 50 11 {47,107,127,281,383,1283}=true := by decide +kernel

theorem hc1316 : searchClosed 50 11 {47,107,127,281,383,1523}=true := by decide +kernel

theorem hc1317 : searchClosed 50 11 {47,107,127,281,383,1531}=true := by decide +kernel

theorem hc1318 : searchClosed 50 11 {47,107,127,281,383,1123,1283}=true := by decide +kernel

theorem hc1319 : searchClosed 50 11 {47,107,127,281,383,1123,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
