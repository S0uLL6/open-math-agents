import SeedBudget.SevenTableParts.Part0501

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5679 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,6143,8191}=true := by
  apply close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,1531,3061,6143,8191}) [{47,53,127,191,211,383,421,1531,3061,6143,8191},{47,53,127,191,211,383,421,1531,3061,6143,8191,16381}]
  · have c : candidates 13 {47,53,127,191,211,383,421,1531,3061,6143,8191}={16381} := by
      have a : available {47,53,127,191,211,383,421,1531,3061,6143,8191}={47,127,191,421,3061,6143,8191} := by decide +kernel
      have s : spent {47,53,127,191,211,383,421,1531,3061,6143,8191}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc5679s0,hc5679s1,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
