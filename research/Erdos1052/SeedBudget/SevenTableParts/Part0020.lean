import SeedBudget.SevenTableParts.Part0019

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc432 : searchClosed 51 10 {47,127,431,863}=true := by decide +kernel

theorem hc433 : searchClosed 51 10 {47,127,431,563,761}=true := by decide +kernel

theorem hc434 : searchClosed 51 10 {47,127,431,751,761}=true := by decide +kernel

theorem hc435 : searchClosed 51 10 {47,127,431,751,863}=true := by decide +kernel

theorem hc436 : searchClosed 52 9 {47,127,431}=true := close_split (k:=51) (L:=9) (P:={47,127,431}) [{47,127,431},{47,127,431,563},{47,127,431,751},{47,127,431,761},{47,127,431,863},{47,127,431,563,761},{47,127,431,751,761},{47,127,431,751,863}] (by decide +kernel) ⟨hc428,hc429,hc430,hc431,hc432,hc433,hc434,hc435,True.intro⟩

theorem hc437 : searchClosed 51 10 {47,127,281,383}=true := by decide +kernel

theorem hc438 : searchClosed 51 10 {47,127,281,383,647}=true := by decide +kernel

theorem hc439 : searchClosed 51 10 {47,127,281,383,761}=true := by decide +kernel

theorem hc440 : searchClosed 51 10 {47,127,281,383,863}=true := by decide +kernel

theorem hc441 : searchClosed 51 10 {47,127,281,383,761,863}=true := by decide +kernel

theorem hc442 : searchClosed 52 9 {47,127,281,383}=true := close_split (k:=51) (L:=9) (P:={47,127,281,383}) [{47,127,281,383},{47,127,281,383,647},{47,127,281,383,761},{47,127,281,383,863},{47,127,281,383,761,863}] (by decide +kernel) ⟨hc437,hc438,hc439,hc440,hc441,True.intro⟩

theorem hc443 : searchClosed 52 9 {47,127,281,431}=true := by decide +kernel

theorem hc444 : searchClosed 52 9 {47,127,383,431}=true := by decide +kernel

theorem hc445 : searchClosed 50 11 {47,127,281,383,431,1123,1523}=true := by decide +kernel

theorem hc446 : searchClosed 50 11 {47,127,281,383,431,1123,1531}=true := by decide +kernel

theorem hc447 : searchClosed 50 11 {47,127,281,383,431,1123,1723}=true := by decide +kernel

theorem hc448 : searchClosed 50 11 {47,127,281,383,431,1523,1531}=true := by decide +kernel

theorem hc449 : searchClosed 50 11 {47,127,281,383,431,1523,1723}=true := by decide +kernel

theorem hc450 : searchClosed 50 11 {47,127,281,383,431,1531,1723}=true := by decide +kernel

theorem hc451 : searchClosed 50 11 {47,127,281,383,431,1123,1523,1531}=true := by decide +kernel

theorem hc452 : searchClosed 50 11 {47,127,281,383,431,1123,1523,1723}=true := by decide +kernel

theorem hc453 : searchClosed 50 11 {47,127,281,383,431,1123,1531,1723}=true := by decide +kernel

theorem hc454 : searchClosed 50 11 {47,127,281,383,431,1523,1531,1723}=true := by decide +kernel

theorem hc455 : searchClosed 50 11 {47,127,281,383,431,1123,1523,1531,1723}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
