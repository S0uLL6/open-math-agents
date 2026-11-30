import SeedBudget.SevenTableParts.Part1649

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9435 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,524287,948091}=true := by decide +kernel
theorem hc9436 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,524287,1048573}=true := by decide +kernel
theorem hc9437 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,524287,1048573,1566847}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
