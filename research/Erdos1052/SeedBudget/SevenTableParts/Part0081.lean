import SeedBudget.SevenTableParts.Part0080

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1392 : searchClosed 50 11 {47,71,107,127,281,283,1123}=true := by decide +kernel

theorem hc1393 : searchClosed 51 10 {47,71,107,127,281,283}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127,281,283}) [{47,71,107,127,281,283},{47,71,107,127,281,283,1123}] (by decide +kernel) ⟨hc1391,hc1392,True.intro⟩

theorem hc1394 : searchClosed 52 9 {47,71,107,127,281,283}=true := close_split (k:=51) (L:=9) (P:={47,71,107,127,281,283}) [{47,71,107,127,281,283}] (by decide +kernel) ⟨hc1393,True.intro⟩

theorem hc1395 : searchClosed 50 11 {47,71,107,127,283,383}=true := by decide +kernel

theorem hc1396 : searchClosed 49 12 {47,71,107,127,283,383,1531}=true := by decide +kernel

theorem hc1397 : searchClosed 49 12 {47,71,107,127,283,383,1531,3061}=true := by decide +kernel

theorem hc1398 : searchClosed 50 11 {47,71,107,127,283,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,107,127,283,383,1531}) [{47,71,107,127,283,383,1531},{47,71,107,127,283,383,1531,3061}] (by decide +kernel) ⟨hc1396,hc1397,True.intro⟩

theorem hc1399 : searchClosed 51 10 {47,71,107,127,283,383}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127,283,383}) [{47,71,107,127,283,383},{47,71,107,127,283,383,1531}] (by decide +kernel) ⟨hc1395,hc1398,True.intro⟩

theorem hc1400 : searchClosed 50 11 {47,71,107,127,283,383,751}=true := by decide +kernel

theorem hc1401 : searchClosed 49 12 {47,71,107,127,283,383,751,1531}=true := by decide +kernel

theorem hc1402 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061}=true := by decide +kernel

theorem hc1403 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061,6007}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
