import SeedBudget.SevenTableParts.Part0082

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1416 : searchClosed 51 10 {47,71,107,127,191,751}=true := by decide +kernel

theorem hc1417 : searchClosed 52 9 {47,71,107,127,191}=true := close_split (k:=51) (L:=9) (P:={47,71,107,127,191}) [{47,71,107,127,191},{47,71,107,127,191,751}] (by decide +kernel) ⟨hc1415,hc1416,True.intro⟩

theorem hc1418 : searchClosed 51 10 {47,71,107,127,191,283}=true := by decide +kernel

theorem hc1419 : searchClosed 48 13 {47,71,107,127,191,283,751}=true := by decide +kernel

theorem hc1420 : searchClosed 48 13 {47,71,107,127,191,283,751,6007}=true := by decide +kernel

theorem hc1421 : searchClosed 48 13 {47,71,107,127,191,283,751,8191}=true := by decide +kernel

theorem hc1422 : searchClosed 48 13 {47,71,107,127,191,283,751,6007,8191}=true := by decide +kernel

theorem hc1423 : searchClosed 49 12 {47,71,107,127,191,283,751}=true := close_split (k:=48) (L:=12) (P:={47,71,107,127,191,283,751}) [{47,71,107,127,191,283,751},{47,71,107,127,191,283,751,6007},{47,71,107,127,191,283,751,8191},{47,71,107,127,191,283,751,6007,8191}] (by decide +kernel) ⟨hc1419,hc1420,hc1421,hc1422,True.intro⟩

theorem hc1424 : searchClosed 50 11 {47,71,107,127,191,283,751}=true := close_split (k:=49) (L:=11) (P:={47,71,107,127,191,283,751}) [{47,71,107,127,191,283,751}] (by decide +kernel) ⟨hc1423,True.intro⟩

theorem hc1425 : searchClosed 51 10 {47,71,107,127,191,283,751}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127,191,283,751}) [{47,71,107,127,191,283,751}] (by decide +kernel) ⟨hc1424,True.intro⟩

theorem hc1426 : searchClosed 52 9 {47,71,107,127,191,283}=true := close_split (k:=51) (L:=9) (P:={47,71,107,127,191,283}) [{47,71,107,127,191,283},{47,71,107,127,191,283,751}] (by decide +kernel) ⟨hc1418,hc1425,True.intro⟩

theorem hc1427 : searchClosed 53 8 {47,71,107,127,191}=true := close_split (k:=52) (L:=8) (P:={47,71,107,127,191}) [{47,71,107,127,191},{47,71,107,127,191,283}] (by decide +kernel) ⟨hc1417,hc1426,True.intro⟩

theorem hc1428 : searchClosed 54 7 {47,71,107,127}=true := close_split (k:=53) (L:=7) (P:={47,71,107,127}) [{47,71,107,127},{47,71,107,127,191}] (by decide +kernel) ⟨hc1414,hc1427,True.intro⟩

theorem hc1429 : searchClosed 55 6 {47}=true := close_split (k:=54) (L:=6) (P:={47}) [{47},{47,71},{47,107},{47,127},{47,71,107},{47,71,127},{47,107,127},{47,71,107,127}] (by decide +kernel) ⟨hc198,hc342,hc375,hc602,hc625,hc1242,hc1356,hc1428,True.intro⟩

theorem hc1430 : searchClosed 52 9 {53}=true := by decide +kernel

theorem hc1431 : searchClosed 52 9 {53,317}=true := by decide +kernel

theorem hc1432 : searchClosed 52 9 {53,383}=true := by decide +kernel

theorem hc1433 : searchClosed 52 9 {53,431}=true := by decide +kernel

theorem hc1434 : searchClosed 52 9 {53,317,383}=true := by decide +kernel

theorem hc1435 : searchClosed 52 9 {53,317,431}=true := by decide +kernel

theorem hc1436 : searchClosed 52 9 {53,383,431}=true := by decide +kernel

theorem hc1437 : searchClosed 53 8 {53}=true := close_split (k:=52) (L:=8) (P:={53}) [{53},{53,317},{53,383},{53,431},{53,317,383},{53,317,431},{53,383,431}] (by decide +kernel) ⟨hc1430,hc1431,hc1432,hc1433,hc1434,hc1435,hc1436,True.intro⟩

theorem hc1438 : searchClosed 52 9 {53,191}=true := by decide +kernel

theorem hc1439 : searchClosed 52 9 {53,191,317}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
