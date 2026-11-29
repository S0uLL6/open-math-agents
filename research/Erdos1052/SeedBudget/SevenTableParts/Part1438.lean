import SeedBudget.SevenTableParts.Part1437

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8721 : searchClosed 27 34 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,1317417151,2147483647,12838666591}=true := by decide +kernel
theorem hc8722 : searchClosed 27 34 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,1317417151,2147483647,17042530303}=true := by decide +kernel
theorem hc8723 : searchClosed 27 34 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,1317417151,2147483647,12838666591,17042530303}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
