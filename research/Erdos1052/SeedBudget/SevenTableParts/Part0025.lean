import SeedBudget.SevenTableParts.Part0024

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc528 : searchClosed 51 10 {47,127,191,431,751,761}=true := by decide +kernel

theorem hc529 : searchClosed 52 9 {47,127,191,431}=true := close_split (k:=51) (L:=9) (P:={47,127,191,431}) [{47,127,191,431},{47,127,191,431,563},{47,127,191,431,751},{47,127,191,431,761},{47,127,191,431,563,761},{47,127,191,431,751,761}] (by decide +kernel) ⟨hc523,hc524,hc525,hc526,hc527,hc528,True.intro⟩

theorem hc530 : searchClosed 50 11 {47,127,191,281,383}=true := by decide +kernel

theorem hc531 : searchClosed 50 11 {47,127,191,281,383,1123}=true := by decide +kernel

theorem hc532 : searchClosed 50 11 {47,127,191,281,383,1151}=true := by decide +kernel

theorem hc533 : searchClosed 50 11 {47,127,191,281,383,1523}=true := by decide +kernel

theorem hc534 : searchClosed 50 11 {47,127,191,281,383,1531}=true := by decide +kernel

theorem hc535 : searchClosed 50 11 {47,127,191,281,383,1123,1151}=true := by decide +kernel

theorem hc536 : searchClosed 50 11 {47,127,191,281,383,1123,1523}=true := by decide +kernel

theorem hc537 : searchClosed 50 11 {47,127,191,281,383,1123,1531}=true := by decide +kernel

theorem hc538 : searchClosed 50 11 {47,127,191,281,383,1151,1523}=true := by decide +kernel

theorem hc539 : searchClosed 50 11 {47,127,191,281,383,1151,1531}=true := by decide +kernel

theorem hc540 : searchClosed 50 11 {47,127,191,281,383,1523,1531}=true := by decide +kernel

theorem hc541 : searchClosed 50 11 {47,127,191,281,383,1123,1151,1523}=true := by decide +kernel

theorem hc542 : searchClosed 50 11 {47,127,191,281,383,1123,1151,1531}=true := by decide +kernel

theorem hc543 : searchClosed 50 11 {47,127,191,281,383,1123,1523,1531}=true := by decide +kernel

theorem hc544 : searchClosed 50 11 {47,127,191,281,383,1151,1523,1531}=true := by decide +kernel

theorem hc545 : searchClosed 50 11 {47,127,191,281,383,1123,1151,1523,1531}=true := by decide +kernel

theorem hc546 : searchClosed 51 10 {47,127,191,281,383}=true := close_split (k:=50) (L:=10) (P:={47,127,191,281,383}) [{47,127,191,281,383},{47,127,191,281,383,1123},{47,127,191,281,383,1151},{47,127,191,281,383,1523},{47,127,191,281,383,1531},{47,127,191,281,383,1123,1151},{47,127,191,281,383,1123,1523},{47,127,191,281,383,1123,1531},{47,127,191,281,383,1151,1523},{47,127,191,281,383,1151,1531},{47,127,191,281,383,1523,1531},{47,127,191,281,383,1123,1151,1523},{47,127,191,281,383,1123,1151,1531},{47,127,191,281,383,1123,1523,1531},{47,127,191,281,383,1151,1523,1531},{47,127,191,281,383,1123,1151,1523,1531}] (by decide +kernel) ⟨hc530,hc531,hc532,hc533,hc534,hc535,hc536,hc537,hc538,hc539,hc540,hc541,hc542,hc543,hc544,hc545,True.intro⟩

theorem hc547 : searchClosed 50 11 {47,127,191,281,383,761}=true := by decide +kernel

theorem hc548 : searchClosed 50 11 {47,127,191,281,383,761,1123}=true := by decide +kernel

theorem hc549 : searchClosed 50 11 {47,127,191,281,383,761,1151}=true := by decide +kernel

theorem hc550 : searchClosed 50 11 {47,127,191,281,383,761,1531}=true := by decide +kernel

theorem hc551 : searchClosed 50 11 {47,127,191,281,383,761,1123,1151}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
