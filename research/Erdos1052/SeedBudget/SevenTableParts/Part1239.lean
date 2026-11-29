import SeedBudget.SevenTableParts.Part1238

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8382 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,3061,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,16381}) [{47,53,127,191,211,383,421,563,1531,3061,8191,16381},{47,53,127,191,211,383,421,563,1531,3061,8191,16381,53887}] (by decide +kernel) ⟨hc8376,hc8381,True.intro⟩

theorem hc8383 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,3061,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,16381}) [{47,53,127,191,211,383,421,563,1531,3061,8191,16381}] (by decide +kernel) ⟨hc8382,True.intro⟩

theorem hc8384 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
