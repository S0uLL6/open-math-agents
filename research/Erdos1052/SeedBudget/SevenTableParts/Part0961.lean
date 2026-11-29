import SeedBudget.SevenTableParts.Part0960

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6766s0 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,131071,524287}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,131071,524287}) [{47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,131071,524287}]
  · have c : candidates 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,131071,524287}=∅ := by
      have a : available {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,131071,524287}={127,191,16381,48991,72031,107773,131071,524287} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,131071,524287}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc6766s0s0,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
