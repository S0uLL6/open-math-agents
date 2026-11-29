import SeedBudget.SevenTableParts.Part0647

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6156 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,131071,262111,524221}=true := by decide +kernel

theorem hc6157 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,131071,262111,524287}=true := by decide +kernel

theorem hc6158 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,131071,262111,388111,524221}=true := by decide +kernel

theorem hc6159 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,131071,262111,388111,524287}=true := by decide +kernel

theorem hc6160 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,131071,262111,524221,524287}=true := by decide +kernel

theorem hc6161 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,53887,107773,131071,262111,388111,524221,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
