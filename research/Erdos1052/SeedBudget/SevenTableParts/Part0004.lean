import SeedBudget.SevenTableParts.Part0003

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc84 : searchClosed 52 9 {71,127,283}=true := close_split (k:=51) (L:=9) (P:={71,127,283}) [{71,127,283},{71,127,283,647},{71,127,283,761},{71,127,283,863},{71,127,283,971},{71,127,283,647,761},{71,127,283,761,863}] (by decide +kernel) ⟨hc77,hc78,hc79,hc80,hc81,hc82,hc83,True.intro⟩

theorem hc85 : searchClosed 52 9 {71,127,383}=true := by decide +kernel

theorem hc86 : searchClosed 52 9 {71,127,431}=true := by decide +kernel

theorem hc87 : searchClosed 52 9 {71,127,283,383}=true := by decide +kernel

theorem hc88 : searchClosed 52 9 {71,127,283,431}=true := by decide +kernel

theorem hc89 : searchClosed 52 9 {71,127,383,431}=true := by decide +kernel

theorem hc90 : searchClosed 52 9 {71,127,283,383,431}=true := by decide +kernel

theorem hc91 : searchClosed 53 8 {71,127}=true := close_split (k:=52) (L:=8) (P:={71,127}) [{71,127},{71,127,283},{71,127,383},{71,127,431},{71,127,283,383},{71,127,283,431},{71,127,383,431},{71,127,283,383,431}] (by decide +kernel) ⟨hc76,hc84,hc85,hc86,hc87,hc88,hc89,hc90,True.intro⟩

theorem hc92 : searchClosed 52 9 {71,127,191}=true := by decide +kernel

theorem hc93 : searchClosed 52 9 {71,127,191,283}=true := by decide +kernel

theorem hc94 : searchClosed 52 9 {71,127,191,383}=true := by decide +kernel

theorem hc95 : searchClosed 52 9 {71,127,191,431}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
