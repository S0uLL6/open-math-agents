import SeedBudget.SevenTableParts.Part0084

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1464 : searchClosed 52 9 {53,71,383}=true := by decide +kernel

theorem hc1465 : searchClosed 52 9 {53,71,283,317}=true := by decide +kernel

theorem hc1466 : searchClosed 52 9 {53,71,283,383}=true := by decide +kernel

theorem hc1467 : searchClosed 52 9 {53,71,317,383}=true := by decide +kernel

theorem hc1468 : searchClosed 52 9 {53,71,283,317,383}=true := by decide +kernel

theorem hc1469 : searchClosed 53 8 {53,71}=true := close_split (k:=52) (L:=8) (P:={53,71}) [{53,71},{53,71,283},{53,71,317},{53,71,383},{53,71,283,317},{53,71,283,383},{53,71,317,383},{53,71,283,317,383}] (by decide +kernel) ⟨hc1461,hc1462,hc1463,hc1464,hc1465,hc1466,hc1467,hc1468,True.intro⟩

theorem hc1470 : searchClosed 52 9 {53,71,191}=true := by decide +kernel

theorem hc1471 : searchClosed 52 9 {53,71,191,283}=true := by decide +kernel

theorem hc1472 : searchClosed 52 9 {53,71,191,317}=true := by decide +kernel

theorem hc1473 : searchClosed 52 9 {53,71,191,383}=true := by decide +kernel

theorem hc1474 : searchClosed 52 9 {53,71,191,283,317}=true := by decide +kernel

theorem hc1475 : searchClosed 52 9 {53,71,191,283,383}=true := by decide +kernel

theorem hc1476 : searchClosed 53 8 {53,71,191}=true := close_split (k:=52) (L:=8) (P:={53,71,191}) [{53,71,191},{53,71,191,283},{53,71,191,317},{53,71,191,383},{53,71,191,283,317},{53,71,191,283,383}] (by decide +kernel) ⟨hc1470,hc1471,hc1472,hc1473,hc1474,hc1475,True.intro⟩

theorem hc1477 : searchClosed 52 9 {53,71,211}=true := by decide +kernel

theorem hc1478 : searchClosed 52 9 {53,71,211,283}=true := by decide +kernel

theorem hc1479 : searchClosed 52 9 {53,71,211,383}=true := by decide +kernel

theorem hc1480 : searchClosed 52 9 {53,71,211,421}=true := by decide +kernel

theorem hc1481 : searchClosed 52 9 {53,71,211,283,383}=true := by decide +kernel

theorem hc1482 : searchClosed 52 9 {53,71,211,283,421}=true := by decide +kernel

theorem hc1483 : searchClosed 52 9 {53,71,211,383,421}=true := by decide +kernel

theorem hc1484 : searchClosed 52 9 {53,71,211,283,383,421}=true := by decide +kernel

theorem hc1485 : searchClosed 53 8 {53,71,211}=true := close_split (k:=52) (L:=8) (P:={53,71,211}) [{53,71,211},{53,71,211,283},{53,71,211,383},{53,71,211,421},{53,71,211,283,383},{53,71,211,283,421},{53,71,211,383,421},{53,71,211,283,383,421}] (by decide +kernel) ⟨hc1477,hc1478,hc1479,hc1480,hc1481,hc1482,hc1483,hc1484,True.intro⟩

theorem hc1486 : searchClosed 52 9 {53,71,191,211}=true := by decide +kernel

theorem hc1487 : searchClosed 52 9 {53,71,191,211,283}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
