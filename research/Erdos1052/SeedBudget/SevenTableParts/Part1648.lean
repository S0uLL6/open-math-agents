import SeedBudget.SevenTableParts.Part1647

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9430 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,524287,862207}=true := by decide +kernel
theorem hc9431 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,524287,862207,1566847}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
