import SeedBudget.SevenTableParts.Part1244

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8385 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,131071}=true := by
  apply close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,131071}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,131071}]
  · have c : candidates 17 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,131071}=∅ := by
      have a : available {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,131071}={127,191,421,3061,9007,16381,131071} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,131071}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc8385s0,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
