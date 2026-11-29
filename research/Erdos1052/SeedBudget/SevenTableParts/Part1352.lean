import SeedBudget.SevenTableParts.Part1351

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8586 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,388111,524287,1048573,3104887}=true := by decide +kernel

theorem hc8587 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,388111,524287,1048573,4194271}=true := by decide +kernel

theorem hc8588 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,131071,144103,388111,524287,1048573,3104887,4194271}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
