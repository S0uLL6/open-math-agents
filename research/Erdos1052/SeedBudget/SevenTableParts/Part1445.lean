import SeedBudget.SevenTableParts.Part1444

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8728 : searchClosed 29 32 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,1317417151,2147483647,4294148101}=true := by decide +kernel
theorem hc8729 : searchClosed 29 32 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,1317417151,2147483647,4261412863,4294148101}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
