import SeedBudget.SevenTableParts.Part0018

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc408 : searchClosed 51 10 {47,127,383}=true := by decide +kernel

theorem hc409 : searchClosed 51 10 {47,127,383,563}=true := by decide +kernel

theorem hc410 : searchClosed 51 10 {47,127,383,647}=true := by decide +kernel

theorem hc411 : searchClosed 51 10 {47,127,383,751}=true := by decide +kernel

theorem hc412 : searchClosed 51 10 {47,127,383,761}=true := by decide +kernel

theorem hc413 : searchClosed 51 10 {47,127,383,863}=true := by decide +kernel

theorem hc414 : searchClosed 51 10 {47,127,383,971}=true := by decide +kernel

theorem hc415 : searchClosed 51 10 {47,127,383,563,647}=true := by decide +kernel

theorem hc416 : searchClosed 51 10 {47,127,383,563,761}=true := by decide +kernel

theorem hc417 : searchClosed 51 10 {47,127,383,563,863}=true := by decide +kernel

theorem hc418 : searchClosed 51 10 {47,127,383,647,751}=true := by decide +kernel

theorem hc419 : searchClosed 51 10 {47,127,383,647,761}=true := by decide +kernel

theorem hc420 : searchClosed 51 10 {47,127,383,751,761}=true := by decide +kernel

theorem hc421 : searchClosed 51 10 {47,127,383,751,863}=true := by decide +kernel

theorem hc422 : searchClosed 51 10 {47,127,383,751,971}=true := by decide +kernel

theorem hc423 : searchClosed 51 10 {47,127,383,761,863}=true := by decide +kernel

theorem hc424 : searchClosed 51 10 {47,127,383,563,761,863}=true := by decide +kernel

theorem hc425 : searchClosed 51 10 {47,127,383,647,751,761}=true := by decide +kernel

theorem hc426 : searchClosed 51 10 {47,127,383,751,761,863}=true := by decide +kernel

theorem hc427 : searchClosed 52 9 {47,127,383}=true := close_split (k:=51) (L:=9) (P:={47,127,383}) [{47,127,383},{47,127,383,563},{47,127,383,647},{47,127,383,751},{47,127,383,761},{47,127,383,863},{47,127,383,971},{47,127,383,563,647},{47,127,383,563,761},{47,127,383,563,863},{47,127,383,647,751},{47,127,383,647,761},{47,127,383,751,761},{47,127,383,751,863},{47,127,383,751,971},{47,127,383,761,863},{47,127,383,563,761,863},{47,127,383,647,751,761},{47,127,383,751,761,863}] (by decide +kernel) ⟨hc408,hc409,hc410,hc411,hc412,hc413,hc414,hc415,hc416,hc417,hc418,hc419,hc420,hc421,hc422,hc423,hc424,hc425,hc426,True.intro⟩

theorem hc428 : searchClosed 51 10 {47,127,431}=true := by decide +kernel

theorem hc429 : searchClosed 51 10 {47,127,431,563}=true := by decide +kernel

theorem hc430 : searchClosed 51 10 {47,127,431,751}=true := by decide +kernel

theorem hc431 : searchClosed 51 10 {47,127,431,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
