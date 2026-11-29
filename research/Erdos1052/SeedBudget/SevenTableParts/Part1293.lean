import SeedBudget.SevenTableParts.Part1292

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8473s1 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,144103,524287,862207,1048573,1724413}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
