import SeedBudget.SevenTableParts.Part1989

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10230 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,3104887,3448831}=true := by decide +kernel
theorem hc10231 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,3104887,3792367}=true := by decide +kernel
theorem hc10232 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,3104887,4194271}=true := by decide +kernel
theorem hc10233 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,3448831,4194271}=true := by decide +kernel
theorem hc10234 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,3792367,4194271}=true := by decide +kernel
theorem hc10235 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,3104887,3448831,4194271}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
