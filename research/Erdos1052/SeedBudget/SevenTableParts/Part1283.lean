import SeedBudget.SevenTableParts.Part1282

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8466 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103,388111,776221}=true := by decide +kernel

theorem hc8467 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103,388111,862207}=true := by decide +kernel

theorem hc8468 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103,388111,776221,862207}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
