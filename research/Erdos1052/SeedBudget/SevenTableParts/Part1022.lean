import SeedBudget.SevenTableParts.Part1021

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc7146 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,3061,6121,9007}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,9007}) [{47,53,127,191,211,383,421,563,1531,3061,6121,9007},{47,53,127,191,211,383,421,563,1531,3061,6121,9007,18013}] (by decide +kernel) ⟨hc6828,hc7145,True.intro⟩

theorem hc7147 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,6121,12241}=true := by decide +kernel

theorem hc7148 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,6121,12241,97927}=true := by decide +kernel

theorem hc7149 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,6121,12241,131071}=true := by decide +kernel

theorem hc7150 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,6121,12241,97927,131071}=true := by decide +kernel

theorem hc7151 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,6121,12241}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,12241}) [{47,53,127,191,211,383,421,563,1531,3061,6121,12241},{47,53,127,191,211,383,421,563,1531,3061,6121,12241,97927},{47,53,127,191,211,383,421,563,1531,3061,6121,12241,131071},{47,53,127,191,211,383,421,563,1531,3061,6121,12241,97927,131071}] (by decide +kernel) ⟨hc7147,hc7148,hc7149,hc7150,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
