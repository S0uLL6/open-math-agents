import SeedBudget.SevenTableParts.Part1323

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8549 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,524287}=true := close_split (k:=41) (L:=19) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,524287}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,524287},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,524287,1048573}] (by decide +kernel) ⟨hc8547,hc8548,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
