import SeedBudget.SevenTableParts.Part0077

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1356 : searchClosed 54 7 {47,107,127}=true := close_split (k:=53) (L:=7) (P:={47,107,127}) [{47,107,127},{47,107,127,191}] (by decide +kernel) ⟨hc1329,hc1355,True.intro⟩

theorem hc1357 : searchClosed 50 11 {47,71,107,127}=true := by decide +kernel

theorem hc1358 : searchClosed 50 11 {47,71,107,127,1283}=true := by decide +kernel

theorem hc1359 : searchClosed 50 11 {47,71,107,127,1523}=true := by decide +kernel

theorem hc1360 : searchClosed 51 10 {47,71,107,127}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127}) [{47,71,107,127},{47,71,107,127,1283},{47,71,107,127,1523}] (by decide +kernel) ⟨hc1357,hc1358,hc1359,True.intro⟩

theorem hc1361 : searchClosed 51 10 {47,71,107,127,563}=true := by decide +kernel

theorem hc1362 : searchClosed 51 10 {47,71,107,127,641}=true := by decide +kernel

theorem hc1363 : searchClosed 50 11 {47,71,107,127,751}=true := by decide +kernel

theorem hc1364 : searchClosed 50 11 {47,71,107,127,751,1283}=true := by decide +kernel

theorem hc1365 : searchClosed 50 11 {47,71,107,127,751,1523}=true := by decide +kernel

theorem hc1366 : searchClosed 51 10 {47,71,107,127,751}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127,751}) [{47,71,107,127,751},{47,71,107,127,751,1283},{47,71,107,127,751,1523}] (by decide +kernel) ⟨hc1363,hc1364,hc1365,True.intro⟩

theorem hc1367 : searchClosed 51 10 {47,71,107,127,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
