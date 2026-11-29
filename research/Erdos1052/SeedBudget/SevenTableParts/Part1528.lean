import SeedBudget.SevenTableParts.Part1527

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8856 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887}=true := by decide +kernel
theorem hc8857 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,262111}=true := by decide +kernel
theorem hc8858 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,262111,388111}=true := by decide +kernel
theorem hc8859 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,262111,524221}=true := by decide +kernel
theorem hc8860 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,262111,524287}=true := by decide +kernel
theorem hc8861 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,262111,388111,524221}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
