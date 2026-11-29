import SeedBudget.SevenTableParts.Part1204

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8331 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,131071,388111,524287}=true := by decide +kernel

theorem hc8332 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,131071,388111,524287,776221}=true := by decide +kernel

theorem hc8333 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,18013,53887,107773,131071,388111,524287,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
