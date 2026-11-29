import SeedBudget.SevenTableParts.Part1458

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8736s1 : searchClosed 24 37 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,53887,107773,131071,144103,524287,295122943,68718952447,83792860861}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
