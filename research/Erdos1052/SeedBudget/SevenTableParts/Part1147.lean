import SeedBudget.SevenTableParts.Part1146

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8218 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,144103},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,262111},{47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,144103,262111}] (by decide +kernel) ⟨hc8198,hc8199,hc8208,hc8217,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
