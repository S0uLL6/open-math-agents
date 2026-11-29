import SeedBudget.SevenTableParts.Part0502

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5680 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,4583,6121,8191}=true := by decide +kernel

theorem hc5681 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,4583,6121,8191,12241}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
