import SeedBudget.SevenTableParts.Part0002

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc72 : searchClosed 51 10 {71,127,863}=true := by decide +kernel

theorem hc73 : searchClosed 51 10 {71,127,971}=true := by decide +kernel

theorem hc74 : searchClosed 51 10 {71,127,647,761}=true := by decide +kernel

theorem hc75 : searchClosed 51 10 {71,127,761,863}=true := by decide +kernel

theorem hc76 : searchClosed 52 9 {71,127}=true := close_split (k:=51) (L:=9) (P:={71,127}) [{71,127},{71,127,647},{71,127,761},{71,127,863},{71,127,971},{71,127,647,761},{71,127,761,863}] (by decide +kernel) ⟨hc69,hc70,hc71,hc72,hc73,hc74,hc75,True.intro⟩

theorem hc77 : searchClosed 51 10 {71,127,283}=true := by decide +kernel

theorem hc78 : searchClosed 51 10 {71,127,283,647}=true := by decide +kernel

theorem hc79 : searchClosed 51 10 {71,127,283,761}=true := by decide +kernel

theorem hc80 : searchClosed 51 10 {71,127,283,863}=true := by decide +kernel

theorem hc81 : searchClosed 51 10 {71,127,283,971}=true := by decide +kernel

theorem hc82 : searchClosed 51 10 {71,127,283,647,761}=true := by decide +kernel

theorem hc83 : searchClosed 51 10 {71,127,283,761,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
