import SeedBudget.SevenTableParts.Part1275

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8454 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,388111,524287}=true := by decide +kernel

theorem hc8455 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,388111,524287,776221}=true := by decide +kernel

theorem hc8456 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,388111,524287,862207}=true := by decide +kernel

theorem hc8457 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,388111,524287,1048573}=true := by decide +kernel

theorem hc8458 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,388111,524287,776221,862207}=true := by decide +kernel

theorem hc8459 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,8191,9007,16381,18013,131071,388111,524287,776221,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
