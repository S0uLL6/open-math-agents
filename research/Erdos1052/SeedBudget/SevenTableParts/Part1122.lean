import SeedBudget.SevenTableParts.Part1121

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8148 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,53887,107773,131071}=true := by decide +kernel

theorem hc8149 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,8191,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,53887}) [{47,53,127,191,211,383,421,563,1531,3061,8191,53887},{47,53,127,191,211,383,421,563,1531,3061,8191,53887,107773},{47,53,127,191,211,383,421,563,1531,3061,8191,53887,131071},{47,53,127,191,211,383,421,563,1531,3061,8191,53887,107773,131071}] (by decide +kernel) ⟨hc8145,hc8146,hc8147,hc8148,True.intro⟩

theorem hc8150 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,3061,8191}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,3061,8191}) [{47,53,127,191,211,383,421,563,1531,3061,8191},{47,53,127,191,211,383,421,563,1531,3061,8191,53887}] (by decide +kernel) ⟨hc8144,hc8149,True.intro⟩

theorem hc8151 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,3061,8191}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,3061,8191}) [{47,53,127,191,211,383,421,563,1531,3061,8191}] (by decide +kernel) ⟨hc8150,True.intro⟩

theorem hc8152 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,8191,9007}=true := by decide +kernel

theorem hc8153 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,53887}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
