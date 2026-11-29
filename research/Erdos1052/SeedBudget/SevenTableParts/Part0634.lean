import SeedBudget.SevenTableParts.Part0633

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6144 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,72031,131071,144061,195967,262111,524221}=true := by decide +kernel

theorem hc6145 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,72031,131071,144061,195967,262111,524287}=true := by decide +kernel

theorem hc6146 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,72031,131071,144061,195967,262111,388111,524221}=true := by decide +kernel

theorem hc6147 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,72031,131071,144061,195967,262111,388111,524287}=true := by decide +kernel

theorem hc6148 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,72031,131071,144061,195967,262111,524221,524287}=true := by decide +kernel

theorem hc6149 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,72031,131071,144061,195967,262111,388111,524221,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
