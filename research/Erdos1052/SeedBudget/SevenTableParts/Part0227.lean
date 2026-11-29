import SeedBudget.SevenTableParts.Part0226

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3070 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1163263}]
  · have c : candidates 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287}={1163263} := by
      have a : available {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287}={71,751,16381,48991,53887,131071,524287} := by decide +kernel
      have s : spent {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc3070s0,hc3070s1,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
