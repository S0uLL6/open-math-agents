import SeedBudget.SevenTableParts.Part1237

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8376 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,8191,16381}=true := by decide +kernel

theorem hc8377 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887}=true := by decide +kernel

theorem hc8378 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887,107773}=true := by decide +kernel

theorem hc8379 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887,131071}=true := by decide +kernel

theorem hc8380 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887,107773,131071}=true := by decide +kernel

theorem hc8381 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887}) [{47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887},{47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887,107773},{47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887,131071},{47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887,107773,131071}] (by decide +kernel) ⟨hc8377,hc8378,hc8379,hc8380,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
