import SeedBudget.SevenTableParts.Part2406

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10850s3 : searchClosed 38 23 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,783421,1048447,2096893,3104887,3448831,4194271,6209773,6267367}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
