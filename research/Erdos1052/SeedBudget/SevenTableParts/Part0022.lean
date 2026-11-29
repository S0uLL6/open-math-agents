import SeedBudget.SevenTableParts.Part0021

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc480 : searchClosed 51 10 {47,127,191,751,761}=true := by decide +kernel

theorem hc481 : searchClosed 51 10 {47,127,191,751,863}=true := by decide +kernel

theorem hc482 : searchClosed 51 10 {47,127,191,751,971}=true := by decide +kernel

theorem hc483 : searchClosed 51 10 {47,127,191,761,863}=true := by decide +kernel

theorem hc484 : searchClosed 51 10 {47,127,191,563,761,863}=true := by decide +kernel

theorem hc485 : searchClosed 51 10 {47,127,191,647,751,761}=true := by decide +kernel

theorem hc486 : searchClosed 51 10 {47,127,191,751,761,863}=true := by decide +kernel

theorem hc487 : searchClosed 52 9 {47,127,191}=true := close_split (k:=51) (L:=9) (P:={47,127,191}) [{47,127,191},{47,127,191,563},{47,127,191,647},{47,127,191,751},{47,127,191,761},{47,127,191,863},{47,127,191,971},{47,127,191,563,647},{47,127,191,563,761},{47,127,191,563,863},{47,127,191,647,751},{47,127,191,647,761},{47,127,191,751,761},{47,127,191,751,863},{47,127,191,751,971},{47,127,191,761,863},{47,127,191,563,761,863},{47,127,191,647,751,761},{47,127,191,751,761,863}] (by decide +kernel) ⟨hc468,hc469,hc470,hc471,hc472,hc473,hc474,hc475,hc476,hc477,hc478,hc479,hc480,hc481,hc482,hc483,hc484,hc485,hc486,True.intro⟩

theorem hc488 : searchClosed 51 10 {47,127,191,281}=true := by decide +kernel

theorem hc489 : searchClosed 51 10 {47,127,191,281,647}=true := by decide +kernel

theorem hc490 : searchClosed 51 10 {47,127,191,281,761}=true := by decide +kernel

theorem hc491 : searchClosed 51 10 {47,127,191,281,863}=true := by decide +kernel

theorem hc492 : searchClosed 51 10 {47,127,191,281,761,863}=true := by decide +kernel

theorem hc493 : searchClosed 52 9 {47,127,191,281}=true := close_split (k:=51) (L:=9) (P:={47,127,191,281}) [{47,127,191,281},{47,127,191,281,647},{47,127,191,281,761},{47,127,191,281,863},{47,127,191,281,761,863}] (by decide +kernel) ⟨hc488,hc489,hc490,hc491,hc492,True.intro⟩

theorem hc494 : searchClosed 51 10 {47,127,191,383}=true := by decide +kernel

theorem hc495 : searchClosed 50 11 {47,127,191,383,563}=true := by decide +kernel

theorem hc496 : searchClosed 50 11 {47,127,191,383,563,1151}=true := by decide +kernel

theorem hc497 : searchClosed 50 11 {47,127,191,383,563,1523}=true := by decide +kernel

theorem hc498 : searchClosed 50 11 {47,127,191,383,563,1531}=true := by decide +kernel

theorem hc499 : searchClosed 50 11 {47,127,191,383,563,1151,1523}=true := by decide +kernel

theorem hc500 : searchClosed 50 11 {47,127,191,383,563,1151,1531}=true := by decide +kernel

theorem hc501 : searchClosed 50 11 {47,127,191,383,563,1523,1531}=true := by decide +kernel

theorem hc502 : searchClosed 50 11 {47,127,191,383,563,1151,1523,1531}=true := by decide +kernel

theorem hc503 : searchClosed 51 10 {47,127,191,383,563}=true := close_split (k:=50) (L:=10) (P:={47,127,191,383,563}) [{47,127,191,383,563},{47,127,191,383,563,1151},{47,127,191,383,563,1523},{47,127,191,383,563,1531},{47,127,191,383,563,1151,1523},{47,127,191,383,563,1151,1531},{47,127,191,383,563,1523,1531},{47,127,191,383,563,1151,1523,1531}] (by decide +kernel) ⟨hc495,hc496,hc497,hc498,hc499,hc500,hc501,hc502,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
