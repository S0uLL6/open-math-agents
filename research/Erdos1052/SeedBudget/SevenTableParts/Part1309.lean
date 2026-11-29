import SeedBudget.SevenTableParts.Part1308

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8542 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,144103}] (by decide +kernel) ⟨hc8522,hc8541,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
