import SeedBudget.SevenTableParts.Part1692

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9912 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,1048447,2096893,3448831,4194271}=true := by decide +kernel
theorem hc9913 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,1048447,2096893,3792367,4194271}=true := by decide +kernel
theorem hc9914 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,1048447,2096893,3109213,3448831,4194271}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
