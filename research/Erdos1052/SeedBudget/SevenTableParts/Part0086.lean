import SeedBudget.SevenTableParts.Part0085

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1488 : searchClosed 52 9 {53,71,191,211,383}=true := by decide +kernel

theorem hc1489 : searchClosed 52 9 {53,71,191,211,421}=true := by decide +kernel

theorem hc1490 : searchClosed 52 9 {53,71,191,211,283,383}=true := by decide +kernel

theorem hc1491 : searchClosed 52 9 {53,71,191,211,283,421}=true := by decide +kernel

theorem hc1492 : searchClosed 52 9 {53,71,191,211,383,421}=true := by decide +kernel

theorem hc1493 : searchClosed 52 9 {53,71,191,211,283,383,421}=true := by decide +kernel

theorem hc1494 : searchClosed 53 8 {53,71,191,211}=true := close_split (k:=52) (L:=8) (P:={53,71,191,211}) [{53,71,191,211},{53,71,191,211,283},{53,71,191,211,383},{53,71,191,211,421},{53,71,191,211,283,383},{53,71,191,211,283,421},{53,71,191,211,383,421},{53,71,191,211,283,383,421}] (by decide +kernel) ⟨hc1486,hc1487,hc1488,hc1489,hc1490,hc1491,hc1492,hc1493,True.intro⟩

theorem hc1495 : searchClosed 54 7 {53,71}=true := close_split (k:=53) (L:=7) (P:={53,71}) [{53,71},{53,71,191},{53,71,211},{53,71,191,211}] (by decide +kernel) ⟨hc1469,hc1476,hc1485,hc1494,True.intro⟩

theorem hc1496 : searchClosed 52 9 {53,107}=true := by decide +kernel

theorem hc1497 : searchClosed 52 9 {53,107,317}=true := by decide +kernel

theorem hc1498 : searchClosed 52 9 {53,107,383}=true := by decide +kernel

theorem hc1499 : searchClosed 53 8 {53,107}=true := close_split (k:=52) (L:=8) (P:={53,107}) [{53,107},{53,107,317},{53,107,383}] (by decide +kernel) ⟨hc1496,hc1497,hc1498,True.intro⟩

theorem hc1500 : searchClosed 53 8 {53,107,191}=true := by decide +kernel

theorem hc1501 : searchClosed 52 9 {53,107,211}=true := by decide +kernel

theorem hc1502 : searchClosed 52 9 {53,107,211,383}=true := by decide +kernel

theorem hc1503 : searchClosed 52 9 {53,107,211,421}=true := by decide +kernel

theorem hc1504 : searchClosed 52 9 {53,107,211,383,421}=true := by decide +kernel

theorem hc1505 : searchClosed 53 8 {53,107,211}=true := close_split (k:=52) (L:=8) (P:={53,107,211}) [{53,107,211},{53,107,211,383},{53,107,211,421},{53,107,211,383,421}] (by decide +kernel) ⟨hc1501,hc1502,hc1503,hc1504,True.intro⟩

theorem hc1506 : searchClosed 53 8 {53,107,191,211}=true := by decide +kernel

theorem hc1507 : searchClosed 54 7 {53,107}=true := close_split (k:=53) (L:=7) (P:={53,107}) [{53,107},{53,107,191},{53,107,211},{53,107,191,211}] (by decide +kernel) ⟨hc1499,hc1500,hc1505,hc1506,True.intro⟩

theorem hc1508 : searchClosed 51 10 {53,127}=true := by decide +kernel

theorem hc1509 : searchClosed 51 10 {53,127,647}=true := by decide +kernel

theorem hc1510 : searchClosed 51 10 {53,127,761}=true := by decide +kernel

theorem hc1511 : searchClosed 51 10 {53,127,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
