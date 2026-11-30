import SeedBudget.SevenTableParts.Part2302

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10695s3 : searchClosed 38 23 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,524287,783421,862207,1048447,1048573,1724413,2096893,4194271,4576063,6267367}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
