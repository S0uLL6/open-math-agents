import SeedBudget.SevenTableParts.Part0020

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc456 : searchClosed 51 10 {47,127,281,383,431}=true := close_split (k:=50) (L:=10) (P:={47,127,281,383,431}) [{47,127,281,383,431,1123,1523},{47,127,281,383,431,1123,1531},{47,127,281,383,431,1123,1723},{47,127,281,383,431,1523,1531},{47,127,281,383,431,1523,1723},{47,127,281,383,431,1531,1723},{47,127,281,383,431,1123,1523,1531},{47,127,281,383,431,1123,1523,1723},{47,127,281,383,431,1123,1531,1723},{47,127,281,383,431,1523,1531,1723},{47,127,281,383,431,1123,1523,1531,1723}] (by decide +kernel) ⟨hc445,hc446,hc447,hc448,hc449,hc450,hc451,hc452,hc453,hc454,hc455,True.intro⟩

theorem hc457 : searchClosed 50 11 {47,127,281,383,431,761}=true := by decide +kernel

theorem hc458 : searchClosed 50 11 {47,127,281,383,431,761,1123}=true := by decide +kernel

theorem hc459 : searchClosed 50 11 {47,127,281,383,431,761,1531}=true := by decide +kernel

theorem hc460 : searchClosed 50 11 {47,127,281,383,431,761,1723}=true := by decide +kernel

theorem hc461 : searchClosed 50 11 {47,127,281,383,431,761,1123,1531}=true := by decide +kernel

theorem hc462 : searchClosed 50 11 {47,127,281,383,431,761,1123,1723}=true := by decide +kernel

theorem hc463 : searchClosed 50 11 {47,127,281,383,431,761,1531,1723}=true := by decide +kernel

theorem hc464 : searchClosed 50 11 {47,127,281,383,431,761,1123,1531,1723}=true := by decide +kernel

theorem hc465 : searchClosed 51 10 {47,127,281,383,431,761}=true := close_split (k:=50) (L:=10) (P:={47,127,281,383,431,761}) [{47,127,281,383,431,761},{47,127,281,383,431,761,1123},{47,127,281,383,431,761,1531},{47,127,281,383,431,761,1723},{47,127,281,383,431,761,1123,1531},{47,127,281,383,431,761,1123,1723},{47,127,281,383,431,761,1531,1723},{47,127,281,383,431,761,1123,1531,1723}] (by decide +kernel) ⟨hc457,hc458,hc459,hc460,hc461,hc462,hc463,hc464,True.intro⟩

theorem hc466 : searchClosed 52 9 {47,127,281,383,431}=true := close_split (k:=51) (L:=9) (P:={47,127,281,383,431}) [{47,127,281,383,431},{47,127,281,383,431,761}] (by decide +kernel) ⟨hc456,hc465,True.intro⟩

theorem hc467 : searchClosed 53 8 {47,127}=true := close_split (k:=52) (L:=8) (P:={47,127}) [{47,127},{47,127,281},{47,127,383},{47,127,431},{47,127,281,383},{47,127,281,431},{47,127,383,431},{47,127,281,383,431}] (by decide +kernel) ⟨hc399,hc407,hc427,hc436,hc442,hc443,hc444,hc466,True.intro⟩

theorem hc468 : searchClosed 51 10 {47,127,191}=true := by decide +kernel

theorem hc469 : searchClosed 51 10 {47,127,191,563}=true := by decide +kernel

theorem hc470 : searchClosed 51 10 {47,127,191,647}=true := by decide +kernel

theorem hc471 : searchClosed 51 10 {47,127,191,751}=true := by decide +kernel

theorem hc472 : searchClosed 51 10 {47,127,191,761}=true := by decide +kernel

theorem hc473 : searchClosed 51 10 {47,127,191,863}=true := by decide +kernel

theorem hc474 : searchClosed 51 10 {47,127,191,971}=true := by decide +kernel

theorem hc475 : searchClosed 51 10 {47,127,191,563,647}=true := by decide +kernel

theorem hc476 : searchClosed 51 10 {47,127,191,563,761}=true := by decide +kernel

theorem hc477 : searchClosed 51 10 {47,127,191,563,863}=true := by decide +kernel

theorem hc478 : searchClosed 51 10 {47,127,191,647,751}=true := by decide +kernel

theorem hc479 : searchClosed 51 10 {47,127,191,647,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
