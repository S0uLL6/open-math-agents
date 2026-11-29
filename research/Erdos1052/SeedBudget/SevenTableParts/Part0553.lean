import SeedBudget.SevenTableParts.Part0552

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5892 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,72031,131071,144061,195967,262111,524221}=true := by decide +kernel

theorem hc5893 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,72031,131071,144061,195967,262111,524287}=true := by decide +kernel

theorem hc5894 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,72031,131071,144061,195967,262111,388111,524221}=true := by decide +kernel

theorem hc5895 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,72031,131071,144061,195967,262111,388111,524287}=true := by decide +kernel

theorem hc5896 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,72031,131071,144061,195967,262111,524221,524287}=true := by decide +kernel

theorem hc5897 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,72031,131071,144061,195967,262111,388111,524221,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
