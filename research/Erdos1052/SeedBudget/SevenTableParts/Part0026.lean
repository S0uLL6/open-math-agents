import SeedBudget.SevenTableParts.Part0025

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc552 : searchClosed 50 11 {47,127,191,281,383,761,1123,1531}=true := by decide +kernel

theorem hc553 : searchClosed 50 11 {47,127,191,281,383,761,1151,1531}=true := by decide +kernel

theorem hc554 : searchClosed 50 11 {47,127,191,281,383,761,1123,1151,1531}=true := by decide +kernel

theorem hc555 : searchClosed 51 10 {47,127,191,281,383,761}=true := close_split (k:=50) (L:=10) (P:={47,127,191,281,383,761}) [{47,127,191,281,383,761},{47,127,191,281,383,761,1123},{47,127,191,281,383,761,1151},{47,127,191,281,383,761,1531},{47,127,191,281,383,761,1123,1151},{47,127,191,281,383,761,1123,1531},{47,127,191,281,383,761,1151,1531},{47,127,191,281,383,761,1123,1151,1531}] (by decide +kernel) ⟨hc547,hc548,hc549,hc550,hc551,hc552,hc553,hc554,True.intro⟩

theorem hc556 : searchClosed 51 10 {47,127,191,281,383,863}=true := by decide +kernel

theorem hc557 : searchClosed 52 9 {47,127,191,281,383}=true := close_split (k:=51) (L:=9) (P:={47,127,191,281,383}) [{47,127,191,281,383},{47,127,191,281,383,761},{47,127,191,281,383,863}] (by decide +kernel) ⟨hc546,hc555,hc556,True.intro⟩

theorem hc558 : searchClosed 50 11 {47,127,191,281,431}=true := by decide +kernel

theorem hc559 : searchClosed 50 11 {47,127,191,281,431,1123}=true := by decide +kernel

theorem hc560 : searchClosed 50 11 {47,127,191,281,431,1523}=true := by decide +kernel

theorem hc561 : searchClosed 50 11 {47,127,191,281,431,1723}=true := by decide +kernel

theorem hc562 : searchClosed 50 11 {47,127,191,281,431,1123,1523}=true := by decide +kernel

theorem hc563 : searchClosed 50 11 {47,127,191,281,431,1123,1723}=true := by decide +kernel

theorem hc564 : searchClosed 50 11 {47,127,191,281,431,1523,1723}=true := by decide +kernel

theorem hc565 : searchClosed 50 11 {47,127,191,281,431,1123,1523,1723}=true := by decide +kernel

theorem hc566 : searchClosed 51 10 {47,127,191,281,431}=true := close_split (k:=50) (L:=10) (P:={47,127,191,281,431}) [{47,127,191,281,431},{47,127,191,281,431,1123},{47,127,191,281,431,1523},{47,127,191,281,431,1723},{47,127,191,281,431,1123,1523},{47,127,191,281,431,1123,1723},{47,127,191,281,431,1523,1723},{47,127,191,281,431,1123,1523,1723}] (by decide +kernel) ⟨hc558,hc559,hc560,hc561,hc562,hc563,hc564,hc565,True.intro⟩

theorem hc567 : searchClosed 51 10 {47,127,191,281,431,761}=true := by decide +kernel

theorem hc568 : searchClosed 52 9 {47,127,191,281,431}=true := close_split (k:=51) (L:=9) (P:={47,127,191,281,431}) [{47,127,191,281,431},{47,127,191,281,431,761}] (by decide +kernel) ⟨hc566,hc567,True.intro⟩

theorem hc569 : searchClosed 50 11 {47,127,191,383,431}=true := by decide +kernel

theorem hc570 : searchClosed 50 11 {47,127,191,383,431,1523}=true := by decide +kernel

theorem hc571 : searchClosed 50 11 {47,127,191,383,431,1531}=true := by decide +kernel

theorem hc572 : searchClosed 50 11 {47,127,191,383,431,1723}=true := by decide +kernel

theorem hc573 : searchClosed 50 11 {47,127,191,383,431,1523,1531}=true := by decide +kernel

theorem hc574 : searchClosed 50 11 {47,127,191,383,431,1523,1723}=true := by decide +kernel

theorem hc575 : searchClosed 50 11 {47,127,191,383,431,1531,1723}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
