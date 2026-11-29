import SeedBudget.SevenTableParts.Part0989

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6816 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,6121,53887,107773,131071}=true := by decide +kernel

theorem hc6817 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,6121,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,53887}) [{47,53,127,191,211,383,421,563,1531,3061,6121,53887},{47,53,127,191,211,383,421,563,1531,3061,6121,53887,107773},{47,53,127,191,211,383,421,563,1531,3061,6121,53887,131071},{47,53,127,191,211,383,421,563,1531,3061,6121,53887,107773,131071}] (by decide +kernel) ⟨hc6813,hc6814,hc6815,hc6816,True.intro⟩

theorem hc6818 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,3061,6121}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,3061,6121}) [{47,53,127,191,211,383,421,563,1531,3061,6121},{47,53,127,191,211,383,421,563,1531,3061,6121,53887}] (by decide +kernel) ⟨hc6812,hc6817,True.intro⟩

theorem hc6819 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,3061,6121}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,3061,6121}) [{47,53,127,191,211,383,421,563,1531,3061,6121}] (by decide +kernel) ⟨hc6818,True.intro⟩

theorem hc6820 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,6121,9007}=true := by decide +kernel

theorem hc6821 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
