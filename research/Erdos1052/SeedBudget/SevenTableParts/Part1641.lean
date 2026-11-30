import SeedBudget.SevenTableParts.Part1640

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9417 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,391711,524287,783421}=true := by decide +kernel
theorem hc9418 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,391711,524287,862207}=true := by decide +kernel
theorem hc9419 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,391711,524287,948091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
