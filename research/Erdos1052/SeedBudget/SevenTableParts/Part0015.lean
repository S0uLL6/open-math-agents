import SeedBudget.SevenTableParts.Part0014

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc324 : searchClosed 52 9 {47,71,191,281,283}=true := close_split (k:=51) (L:=9) (P:={47,71,191,281,283}) [{47,71,191,281,283}] (by decide +kernel) ⟨hc323,True.intro⟩

theorem hc325 : searchClosed 52 9 {47,71,191,281,383}=true := by decide +kernel

theorem hc326 : searchClosed 51 10 {47,71,191,283,383}=true := by decide +kernel

theorem hc327 : searchClosed 51 10 {47,71,191,283,383,563}=true := by decide +kernel

theorem hc328 : searchClosed 51 10 {47,71,191,283,383,751}=true := by decide +kernel

theorem hc329 : searchClosed 52 9 {47,71,191,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,191,283,383}) [{47,71,191,283,383},{47,71,191,283,383,563},{47,71,191,283,383,751}] (by decide +kernel) ⟨hc326,hc327,hc328,True.intro⟩

theorem hc330 : searchClosed 52 9 {47,71,191,283,431}=true := by decide +kernel

theorem hc331 : searchClosed 50 11 {47,71,191,281,283,383}=true := by decide +kernel

theorem hc332 : searchClosed 50 11 {47,71,191,281,283,383,1123}=true := by decide +kernel

theorem hc333 : searchClosed 50 11 {47,71,191,281,283,383,1531}=true := by decide +kernel

theorem hc334 : searchClosed 50 11 {47,71,191,281,283,383,1697}=true := by decide +kernel

theorem hc335 : searchClosed 50 11 {47,71,191,281,283,383,1123,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
