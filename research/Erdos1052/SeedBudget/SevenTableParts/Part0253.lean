import SeedBudget.SevenTableParts.Part0252

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3179 : searchClosed 38 23 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,6152191}=true := by
  apply close_split (k:=37) (L:=23) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,6152191}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,6152191}]
  · have c : candidates 23 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,6152191}=∅ := by
      have a : available {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,6152191}={71,16381,48991,107773,131071,1048573,6152191} := by decide +kernel
      have s : spent {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,6152191}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc3179s0,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
