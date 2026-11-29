import SeedBudget.SevenTableParts.Part0017

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc384 : searchClosed 51 10 {47,127,563,761}=true := by decide +kernel

theorem hc385 : searchClosed 51 10 {47,127,563,863}=true := by decide +kernel

theorem hc386 : searchClosed 51 10 {47,127,563,971}=true := by decide +kernel

theorem hc387 : searchClosed 51 10 {47,127,647,751}=true := by decide +kernel

theorem hc388 : searchClosed 51 10 {47,127,647,761}=true := by decide +kernel

theorem hc389 : searchClosed 51 10 {47,127,751,761}=true := by decide +kernel

theorem hc390 : searchClosed 51 10 {47,127,751,863}=true := by decide +kernel

theorem hc391 : searchClosed 51 10 {47,127,751,971}=true := by decide +kernel

theorem hc392 : searchClosed 51 10 {47,127,761,863}=true := by decide +kernel

theorem hc393 : searchClosed 51 10 {47,127,761,971}=true := by decide +kernel

theorem hc394 : searchClosed 51 10 {47,127,563,647,761}=true := by decide +kernel

theorem hc395 : searchClosed 51 10 {47,127,563,761,863}=true := by decide +kernel

theorem hc396 : searchClosed 51 10 {47,127,647,751,761}=true := by decide +kernel

theorem hc397 : searchClosed 51 10 {47,127,751,761,863}=true := by decide +kernel

theorem hc398 : searchClosed 51 10 {47,127,751,761,971}=true := by decide +kernel

theorem hc399 : searchClosed 52 9 {47,127}=true := close_split (k:=51) (L:=9) (P:={47,127}) [{47,127},{47,127,563},{47,127,647},{47,127,751},{47,127,761},{47,127,863},{47,127,971},{47,127,563,647},{47,127,563,761},{47,127,563,863},{47,127,563,971},{47,127,647,751},{47,127,647,761},{47,127,751,761},{47,127,751,863},{47,127,751,971},{47,127,761,863},{47,127,761,971},{47,127,563,647,761},{47,127,563,761,863},{47,127,647,751,761},{47,127,751,761,863},{47,127,751,761,971}] (by decide +kernel) ⟨hc376,hc377,hc378,hc379,hc380,hc381,hc382,hc383,hc384,hc385,hc386,hc387,hc388,hc389,hc390,hc391,hc392,hc393,hc394,hc395,hc396,hc397,hc398,True.intro⟩

theorem hc400 : searchClosed 51 10 {47,127,281}=true := by decide +kernel

theorem hc401 : searchClosed 51 10 {47,127,281,647}=true := by decide +kernel

theorem hc402 : searchClosed 51 10 {47,127,281,761}=true := by decide +kernel

theorem hc403 : searchClosed 51 10 {47,127,281,863}=true := by decide +kernel

theorem hc404 : searchClosed 51 10 {47,127,281,971}=true := by decide +kernel

theorem hc405 : searchClosed 51 10 {47,127,281,647,761}=true := by decide +kernel

theorem hc406 : searchClosed 51 10 {47,127,281,761,863}=true := by decide +kernel

theorem hc407 : searchClosed 52 9 {47,127,281}=true := close_split (k:=51) (L:=9) (P:={47,127,281}) [{47,127,281},{47,127,281,647},{47,127,281,761},{47,127,281,863},{47,127,281,971},{47,127,281,647,761},{47,127,281,761,863}] (by decide +kernel) ⟨hc400,hc401,hc402,hc403,hc404,hc405,hc406,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
