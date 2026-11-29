import SeedBudget.SevenTableParts.Part0876

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6636 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,107773,131071,524287}=true := by
  apply close_split (k:=41) (L:=19) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,107773,131071,524287}) [{47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,107773,131071,524287},{47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,107773,131071,524287,1048573}]
  · have c : candidates 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,107773,131071,524287}={1048573} := by
      have a : available {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,107773,131071,524287}={127,191,1531,2251,16381,107773,131071,524287} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,107773,131071,524287}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc6636s0,hc6636s1,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
