import SeedBudget.HalfTableParts.Part024

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc540 : searchClosed 23 10 {47,71,127,191}=true := by decide +kernel

theorem hc541 : searchClosed 23 10 {47,71,127,191,563}=true := by decide +kernel

theorem hc542 : searchClosed 23 10 {47,71,127,191,751}=true := by decide +kernel

theorem hc543 : searchClosed 23 10 {47,71,127,191,761}=true := by decide +kernel

theorem hc544 : searchClosed 23 10 {47,71,127,191,563,761}=true := by decide +kernel

theorem hc545 : searchClosed 23 10 {47,71,127,191,751,761}=true := by decide +kernel

theorem hc546 : searchClosed 24 9 {47,71,127,191}=true := close_split (k:=23) (L:=9) (P:={47,71,127,191}) [{47,71,127,191},{47,71,127,191,563},{47,71,127,191,751},{47,71,127,191,761},{47,71,127,191,563,761},{47,71,127,191,751,761}] (by decide +kernel) ⟨hc540,hc541,hc542,hc543,hc544,hc545,True.intro⟩

theorem hc547 : searchClosed 22 11 {47,71,127,191,281}=true := by decide +kernel

theorem hc548 : searchClosed 22 11 {47,71,127,191,281,1123}=true := by decide +kernel

theorem hc549 : searchClosed 22 11 {47,71,127,191,281,1523}=true := by decide +kernel

theorem hc550 : searchClosed 22 11 {47,71,127,191,281,1123,1523}=true := by decide +kernel

theorem hc551 : searchClosed 23 10 {47,71,127,191,281}=true := close_split (k:=22) (L:=10) (P:={47,71,127,191,281}) [{47,71,127,191,281},{47,71,127,191,281,1123},{47,71,127,191,281,1523},{47,71,127,191,281,1123,1523}] (by decide +kernel) ⟨hc547,hc548,hc549,hc550,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
