import SeedBudget.SevenTableParts.Part0558

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5932 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031}) [{47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031},{47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,144061},{47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,262111},{47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,144061,262111}] (by decide +kernel) ⟨hc5912,hc5913,hc5922,hc5931,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
