import SeedBudget.SevenTableParts.Part0754

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6391 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967}=true := by
  apply close_split (k:=42) (L:=18) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967}) [{47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967},{47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967,388111},{47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967,524287},{47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967,388111,524287}]
  · have c : candidates 18 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967}={388111,524287} := by
      have a : available {47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967}={127,191,421,2251,16381,131071,195967} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc6391s0,hc6391s1,hc6391s2,hc6391s3,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
