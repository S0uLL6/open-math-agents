import SeedBudget.SevenTableParts.Part0078

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1368 : searchClosed 51 10 {47,71,107,127,641,751}=true := by decide +kernel

theorem hc1369 : searchClosed 51 10 {47,71,107,127,751,761}=true := by decide +kernel

theorem hc1370 : searchClosed 52 9 {47,71,107,127}=true := close_split (k:=51) (L:=9) (P:={47,71,107,127}) [{47,71,107,127},{47,71,107,127,563},{47,71,107,127,641},{47,71,107,127,751},{47,71,107,127,761},{47,71,107,127,641,751},{47,71,107,127,751,761}] (by decide +kernel) ⟨hc1360,hc1361,hc1362,hc1366,hc1367,hc1368,hc1369,True.intro⟩

theorem hc1371 : searchClosed 52 9 {47,71,107,127,281}=true := by decide +kernel

theorem hc1372 : searchClosed 50 11 {47,71,107,127,283}=true := by decide +kernel

theorem hc1373 : searchClosed 50 11 {47,71,107,127,283,1283}=true := by decide +kernel

theorem hc1374 : searchClosed 50 11 {47,71,107,127,283,1523}=true := by decide +kernel

theorem hc1375 : searchClosed 50 11 {47,71,107,127,283,1697}=true := by decide +kernel

theorem hc1376 : searchClosed 51 10 {47,71,107,127,283}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127,283}) [{47,71,107,127,283},{47,71,107,127,283,1283},{47,71,107,127,283,1523},{47,71,107,127,283,1697}] (by decide +kernel) ⟨hc1372,hc1373,hc1374,hc1375,True.intro⟩

theorem hc1377 : searchClosed 51 10 {47,71,107,127,283,563}=true := by decide +kernel

theorem hc1378 : searchClosed 51 10 {47,71,107,127,283,641}=true := by decide +kernel

theorem hc1379 : searchClosed 50 11 {47,71,107,127,283,751}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
