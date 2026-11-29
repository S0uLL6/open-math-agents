import SeedBudget.SevenTableParts.Part0577

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5946 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,131071,262111}=true := by decide +kernel

theorem hc5947 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,131071,262111,388111}=true := by decide +kernel

theorem hc5948 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,131071,262111,524221}=true := by decide +kernel

theorem hc5949 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,131071,262111,524287}=true := by decide +kernel

theorem hc5950 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,131071,262111,388111,524221}=true := by decide +kernel

theorem hc5951 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,48991,72031,131071,262111,388111,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
