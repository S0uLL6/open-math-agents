import SeedBudget.SevenTableParts.Part0923

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6712s1 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,131071,524287,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
