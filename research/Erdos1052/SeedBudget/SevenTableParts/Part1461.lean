import SeedBudget.SevenTableParts.Part1460

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8737 : searchClosed 25 36 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,295122943,38308672123,56504090623}=true := by decide +kernel
theorem hc8738 : searchClosed 25 36 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,295122943,38308672123,68718952447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
