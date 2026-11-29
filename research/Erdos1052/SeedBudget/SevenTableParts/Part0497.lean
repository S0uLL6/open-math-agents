import SeedBudget.SevenTableParts.Part0496

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5664 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,4583,8191}=true := by decide +kernel

theorem hc5665 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,5051,6121}=true := by decide +kernel

theorem hc5666 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,5051,8191}=true := by decide +kernel

theorem hc5667 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,6143}=true := by decide +kernel

theorem hc5668 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,6143,12241}=true := by decide +kernel

theorem hc5669 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,6121,6143}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,1531,3061,6121,6143}) [{47,53,127,191,211,383,421,1531,3061,6121,6143},{47,53,127,191,211,383,421,1531,3061,6121,6143,12241}] (by decide +kernel) ⟨hc5667,hc5668,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
