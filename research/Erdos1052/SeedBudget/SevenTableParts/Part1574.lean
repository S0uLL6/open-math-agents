import SeedBudget.SevenTableParts.Part1573

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc8949 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,262111,388111,524221,524287,776221}=true := by decide +kernel
theorem hc8950 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,262111,388111,524221,524287,783487}=true := by decide +kernel
theorem hc8951 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,53887,107773,131071,262111,388111,524221,524287,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
