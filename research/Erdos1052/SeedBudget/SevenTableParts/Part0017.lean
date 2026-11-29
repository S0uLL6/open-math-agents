import SeedBudget.SevenTableParts.Part0016

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc360 : searchClosed 51 10 {47,107,191,751}=true := by decide +kernel

theorem hc361 : searchClosed 51 10 {47,107,191,563,641}=true := by decide +kernel

theorem hc362 : searchClosed 51 10 {47,107,191,641,751}=true := by decide +kernel

theorem hc363 : searchClosed 52 9 {47,107,191}=true := close_split (k:=51) (L:=9) (P:={47,107,191}) [{47,107,191},{47,107,191,563},{47,107,191,641},{47,107,191,751},{47,107,191,563,641},{47,107,191,641,751}] (by decide +kernel) ⟨hc357,hc358,hc359,hc360,hc361,hc362,True.intro⟩

theorem hc364 : searchClosed 51 10 {47,107,191,281}=true := by decide +kernel

theorem hc365 : searchClosed 51 10 {47,107,191,281,641}=true := by decide +kernel

theorem hc366 : searchClosed 52 9 {47,107,191,281}=true := close_split (k:=51) (L:=9) (P:={47,107,191,281}) [{47,107,191,281},{47,107,191,281,641}] (by decide +kernel) ⟨hc364,hc365,True.intro⟩

theorem hc367 : searchClosed 51 10 {47,107,191,383}=true := by decide +kernel

theorem hc368 : searchClosed 51 10 {47,107,191,383,563}=true := by decide +kernel

theorem hc369 : searchClosed 51 10 {47,107,191,383,641}=true := by decide +kernel

theorem hc370 : searchClosed 51 10 {47,107,191,383,751}=true := by decide +kernel

theorem hc371 : searchClosed 51 10 {47,107,191,383,641,751}=true := by decide +kernel

theorem hc372 : searchClosed 52 9 {47,107,191,383}=true := close_split (k:=51) (L:=9) (P:={47,107,191,383}) [{47,107,191,383},{47,107,191,383,563},{47,107,191,383,641},{47,107,191,383,751},{47,107,191,383,641,751}] (by decide +kernel) ⟨hc367,hc368,hc369,hc370,hc371,True.intro⟩

theorem hc373 : searchClosed 52 9 {47,107,191,281,383}=true := by decide +kernel

theorem hc374 : searchClosed 53 8 {47,107,191}=true := close_split (k:=52) (L:=8) (P:={47,107,191}) [{47,107,191},{47,107,191,281},{47,107,191,383},{47,107,191,281,383}] (by decide +kernel) ⟨hc363,hc366,hc372,hc373,True.intro⟩

theorem hc375 : searchClosed 54 7 {47,107}=true := close_split (k:=53) (L:=7) (P:={47,107}) [{47,107},{47,107,191}] (by decide +kernel) ⟨hc356,hc374,True.intro⟩

theorem hc376 : searchClosed 51 10 {47,127}=true := by decide +kernel

theorem hc377 : searchClosed 51 10 {47,127,563}=true := by decide +kernel

theorem hc378 : searchClosed 51 10 {47,127,647}=true := by decide +kernel

theorem hc379 : searchClosed 51 10 {47,127,751}=true := by decide +kernel

theorem hc380 : searchClosed 51 10 {47,127,761}=true := by decide +kernel

theorem hc381 : searchClosed 51 10 {47,127,863}=true := by decide +kernel

theorem hc382 : searchClosed 51 10 {47,127,971}=true := by decide +kernel

theorem hc383 : searchClosed 51 10 {47,127,563,647}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
