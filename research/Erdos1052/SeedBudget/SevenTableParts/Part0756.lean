import SeedBudget.SevenTableParts.Part0755

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6392 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071}) [{47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071},{47,53,127,191,211,383,421,563,1531,2251,8191,16381,131071,195967}] (by decide +kernel) ⟨hc6390,hc6391,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
