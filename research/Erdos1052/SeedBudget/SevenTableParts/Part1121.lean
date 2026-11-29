import SeedBudget.SevenTableParts.Part1120

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8142 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241}) [{47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241}] (by decide +kernel) ⟨hc8141,True.intro⟩

theorem hc8143 : searchClosed 48 13 {47,53,127,191,211,383,421,563,1531,3061,6121}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,563,1531,3061,6121}) [{47,53,127,191,211,383,421,563,1531,3061,6121},{47,53,127,191,211,383,421,563,1531,3061,6121,9007},{47,53,127,191,211,383,421,563,1531,3061,6121,12241},{47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241}] (by decide +kernel) ⟨hc6819,hc7146,hc7212,hc8142,True.intro⟩

theorem hc8144 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,8191}=true := by decide +kernel

theorem hc8145 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,53887}=true := by decide +kernel

theorem hc8146 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,53887,107773}=true := by decide +kernel

theorem hc8147 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,53887,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
