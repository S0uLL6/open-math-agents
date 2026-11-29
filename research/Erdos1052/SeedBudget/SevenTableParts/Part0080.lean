import SeedBudget.SevenTableParts.Part0079

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1380 : searchClosed 50 11 {47,71,107,127,283,751,1283}=true := by decide +kernel

theorem hc1381 : searchClosed 50 11 {47,71,107,127,283,751,1523}=true := by decide +kernel

theorem hc1382 : searchClosed 50 11 {47,71,107,127,283,751,1697}=true := by decide +kernel

theorem hc1383 : searchClosed 51 10 {47,71,107,127,283,751}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127,283,751}) [{47,71,107,127,283,751},{47,71,107,127,283,751,1283},{47,71,107,127,283,751,1523},{47,71,107,127,283,751,1697}] (by decide +kernel) ⟨hc1379,hc1380,hc1381,hc1382,True.intro⟩

theorem hc1384 : searchClosed 51 10 {47,71,107,127,283,761}=true := by decide +kernel

theorem hc1385 : searchClosed 51 10 {47,71,107,127,283,641,751}=true := by decide +kernel

theorem hc1386 : searchClosed 51 10 {47,71,107,127,283,751,761}=true := by decide +kernel

theorem hc1387 : searchClosed 52 9 {47,71,107,127,283}=true := close_split (k:=51) (L:=9) (P:={47,71,107,127,283}) [{47,71,107,127,283},{47,71,107,127,283,563},{47,71,107,127,283,641},{47,71,107,127,283,751},{47,71,107,127,283,761},{47,71,107,127,283,641,751},{47,71,107,127,283,751,761}] (by decide +kernel) ⟨hc1376,hc1377,hc1378,hc1383,hc1384,hc1385,hc1386,True.intro⟩

theorem hc1388 : searchClosed 51 10 {47,71,107,127,383}=true := by decide +kernel

theorem hc1389 : searchClosed 51 10 {47,71,107,127,383,751}=true := by decide +kernel

theorem hc1390 : searchClosed 52 9 {47,71,107,127,383}=true := close_split (k:=51) (L:=9) (P:={47,71,107,127,383}) [{47,71,107,127,383},{47,71,107,127,383,751}] (by decide +kernel) ⟨hc1388,hc1389,True.intro⟩

theorem hc1391 : searchClosed 50 11 {47,71,107,127,281,283}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
