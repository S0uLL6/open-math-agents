import SeedBudget.SevenTableParts.Part2259

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10683s5 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,1048447,1048573,2096893,3792367,4194271}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
