import SeedBudget.SevenTableParts.Part2389

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10842 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,783421,1048447,2096893,3448831}=true := by decide +kernel
theorem hc10843 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,783421,1048447,2096893,3792367}=true := by decide +kernel
theorem hc10844 : searchClosed 39 22 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,783421,1048447,2096893,4194271}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
