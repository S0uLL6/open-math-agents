import SeedBudget.SevenTableParts.Part0076

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1344 : searchClosed 51 10 {47,107,127,191,281,761}=true := by decide +kernel

theorem hc1345 : searchClosed 52 9 {47,107,127,191,281}=true := close_split (k:=51) (L:=9) (P:={47,107,127,191,281}) [{47,107,127,191,281},{47,107,127,191,281,641},{47,107,127,191,281,761}] (by decide +kernel) ⟨hc1342,hc1343,hc1344,True.intro⟩

theorem hc1346 : searchClosed 51 10 {47,107,127,191,383}=true := by decide +kernel

theorem hc1347 : searchClosed 51 10 {47,107,127,191,383,563}=true := by decide +kernel

theorem hc1348 : searchClosed 51 10 {47,107,127,191,383,641}=true := by decide +kernel

theorem hc1349 : searchClosed 51 10 {47,107,127,191,383,751}=true := by decide +kernel

theorem hc1350 : searchClosed 51 10 {47,107,127,191,383,761}=true := by decide +kernel

theorem hc1351 : searchClosed 51 10 {47,107,127,191,383,641,751}=true := by decide +kernel

theorem hc1352 : searchClosed 51 10 {47,107,127,191,383,751,761}=true := by decide +kernel

theorem hc1353 : searchClosed 52 9 {47,107,127,191,383}=true := close_split (k:=51) (L:=9) (P:={47,107,127,191,383}) [{47,107,127,191,383},{47,107,127,191,383,563},{47,107,127,191,383,641},{47,107,127,191,383,751},{47,107,127,191,383,761},{47,107,127,191,383,641,751},{47,107,127,191,383,751,761}] (by decide +kernel) ⟨hc1346,hc1347,hc1348,hc1349,hc1350,hc1351,hc1352,True.intro⟩

theorem hc1354 : searchClosed 52 9 {47,107,127,191,281,383}=true := by decide +kernel

theorem hc1355 : searchClosed 53 8 {47,107,127,191}=true := close_split (k:=52) (L:=8) (P:={47,107,127,191}) [{47,107,127,191},{47,107,127,191,281},{47,107,127,191,383},{47,107,127,191,281,383}] (by decide +kernel) ⟨hc1341,hc1345,hc1353,hc1354,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
