import SeedBudget.SevenTableParts.Part0524

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5850 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,131071,195967,262111,388111}=true := by decide +kernel

theorem hc5851 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,131071,195967,262111,524221}=true := by decide +kernel

theorem hc5852 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,131071,195967,262111,524287}=true := by decide +kernel

theorem hc5853 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,131071,195967,262111,388111,524221}=true := by decide +kernel

theorem hc5854 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,131071,195967,262111,388111,524287}=true := by decide +kernel

theorem hc5855 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,131071,195967,262111,524221,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
