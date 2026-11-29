import SeedBudget.SevenTableParts.Part1544

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8898 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,388111}=true := by decide +kernel
theorem hc8899 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,388111,776221}=true := by decide +kernel
theorem hc8900 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,388111,783487}=true := by decide +kernel
theorem hc8901 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,388111,1048447}=true := by decide +kernel
theorem hc8902 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,388111,776221,783487}=true := by decide +kernel
theorem hc8903 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,388111,776221,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
