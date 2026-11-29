import SeedBudget.SevenTableParts.Part0022

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc504 : searchClosed 51 10 {47,127,191,383,647}=true := by decide +kernel

theorem hc505 : searchClosed 50 11 {47,127,191,383,751,1151}=true := by decide +kernel

theorem hc506 : searchClosed 50 11 {47,127,191,383,751,1523}=true := by decide +kernel

theorem hc507 : searchClosed 50 11 {47,127,191,383,751,1531}=true := by decide +kernel

theorem hc508 : searchClosed 50 11 {47,127,191,383,751,1151,1523}=true := by decide +kernel

theorem hc509 : searchClosed 50 11 {47,127,191,383,751,1151,1531}=true := by decide +kernel

theorem hc510 : searchClosed 50 11 {47,127,191,383,751,1523,1531}=true := by decide +kernel

theorem hc511 : searchClosed 50 11 {47,127,191,383,751,1151,1523,1531}=true := by decide +kernel

theorem hc512 : searchClosed 51 10 {47,127,191,383,751}=true := close_split (k:=50) (L:=10) (P:={47,127,191,383,751}) [{47,127,191,383,751,1151},{47,127,191,383,751,1523},{47,127,191,383,751,1531},{47,127,191,383,751,1151,1523},{47,127,191,383,751,1151,1531},{47,127,191,383,751,1523,1531},{47,127,191,383,751,1151,1523,1531}] (by decide +kernel) ⟨hc505,hc506,hc507,hc508,hc509,hc510,hc511,True.intro⟩

theorem hc513 : searchClosed 51 10 {47,127,191,383,761}=true := by decide +kernel

theorem hc514 : searchClosed 51 10 {47,127,191,383,863}=true := by decide +kernel

theorem hc515 : searchClosed 51 10 {47,127,191,383,563,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
