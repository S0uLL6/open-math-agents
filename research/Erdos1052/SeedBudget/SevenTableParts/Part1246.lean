import SeedBudget.SevenTableParts.Part1245

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8386 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,131071}] (by decide +kernel) ⟨hc8384,hc8385,True.intro⟩

theorem hc8387 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,53887}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
