import SeedBudget.SevenTableParts.Part1471

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8775 : searchClosed 28 33 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,295122943,8522760703}=true := close_split (k:=27) (L:=33) (P:={47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,295122943,8522760703}) [{47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,295122943,8522760703}] (by decide +kernel) ⟨hc8774,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
