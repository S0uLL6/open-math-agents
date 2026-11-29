import SeedBudget.SevenTableParts.Part1182

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8301 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,144103,388111,524287,1048447}=true := by decide +kernel

theorem hc8302 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,144103,388111,524287,1048573}=true := by decide +kernel

theorem hc8303 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,131071,144103,388111,524287,776221,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
