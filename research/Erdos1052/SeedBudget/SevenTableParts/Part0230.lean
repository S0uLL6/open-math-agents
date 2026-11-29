import SeedBudget.SevenTableParts.Part0229

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3071 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573}=true := by
  apply close_split (k:=40) (L:=20) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573,1163263}]
  · have c : candidates 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573}={1163263} := by
      have a : available {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573}={71,751,16381,48991,53887,131071,1048573} := by decide +kernel
      have s : spent {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573}=7 := by decide +kernel
      rw [candidates,a,s]
      decide +kernel
    rw [c]
    decide +kernel
  · exact ⟨hc3071s0,hc3071s1,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
