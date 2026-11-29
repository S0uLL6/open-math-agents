import SeedBudget.SevenTableParts.Part0083

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1440 : searchClosed 52 9 {53,191,383}=true := by decide +kernel

theorem hc1441 : searchClosed 52 9 {53,191,431}=true := by decide +kernel

theorem hc1442 : searchClosed 52 9 {53,191,317,383}=true := by decide +kernel

theorem hc1443 : searchClosed 53 8 {53,191}=true := close_split (k:=52) (L:=8) (P:={53,191}) [{53,191},{53,191,317},{53,191,383},{53,191,431},{53,191,317,383}] (by decide +kernel) ⟨hc1438,hc1439,hc1440,hc1441,hc1442,True.intro⟩

theorem hc1444 : searchClosed 52 9 {53,211}=true := by decide +kernel

theorem hc1445 : searchClosed 52 9 {53,211,383}=true := by decide +kernel

theorem hc1446 : searchClosed 52 9 {53,211,421}=true := by decide +kernel

theorem hc1447 : searchClosed 52 9 {53,211,431}=true := by decide +kernel

theorem hc1448 : searchClosed 52 9 {53,211,383,421}=true := by decide +kernel

theorem hc1449 : searchClosed 52 9 {53,211,383,431}=true := by decide +kernel

theorem hc1450 : searchClosed 52 9 {53,211,421,431}=true := by decide +kernel

theorem hc1451 : searchClosed 52 9 {53,211,383,421,431}=true := by decide +kernel

theorem hc1452 : searchClosed 53 8 {53,211}=true := close_split (k:=52) (L:=8) (P:={53,211}) [{53,211},{53,211,383},{53,211,421},{53,211,431},{53,211,383,421},{53,211,383,431},{53,211,421,431},{53,211,383,421,431}] (by decide +kernel) ⟨hc1444,hc1445,hc1446,hc1447,hc1448,hc1449,hc1450,hc1451,True.intro⟩

theorem hc1453 : searchClosed 52 9 {53,191,211}=true := by decide +kernel

theorem hc1454 : searchClosed 52 9 {53,191,211,383}=true := by decide +kernel

theorem hc1455 : searchClosed 52 9 {53,191,211,421}=true := by decide +kernel

theorem hc1456 : searchClosed 52 9 {53,191,211,431}=true := by decide +kernel

theorem hc1457 : searchClosed 52 9 {53,191,211,383,421}=true := by decide +kernel

theorem hc1458 : searchClosed 52 9 {53,191,211,421,431}=true := by decide +kernel

theorem hc1459 : searchClosed 53 8 {53,191,211}=true := close_split (k:=52) (L:=8) (P:={53,191,211}) [{53,191,211},{53,191,211,383},{53,191,211,421},{53,191,211,431},{53,191,211,383,421},{53,191,211,421,431}] (by decide +kernel) ⟨hc1453,hc1454,hc1455,hc1456,hc1457,hc1458,True.intro⟩

theorem hc1460 : searchClosed 54 7 {53}=true := close_split (k:=53) (L:=7) (P:={53}) [{53},{53,191},{53,211},{53,191,211}] (by decide +kernel) ⟨hc1437,hc1443,hc1452,hc1459,True.intro⟩

theorem hc1461 : searchClosed 52 9 {53,71}=true := by decide +kernel

theorem hc1462 : searchClosed 52 9 {53,71,283}=true := by decide +kernel

theorem hc1463 : searchClosed 52 9 {53,71,317}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
