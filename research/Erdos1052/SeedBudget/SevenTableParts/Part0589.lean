import SeedBudget.SevenTableParts.Part0588

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6048 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773}) [{47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773},{47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,195967},{47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,262111},{47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,195967,262111}] (by decide +kernel) ⟨hc6028,hc6029,hc6038,hc6047,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
