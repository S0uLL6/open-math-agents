import SeedBudget.SevenTableParts.Part1607

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9188s1 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,862207,1048447,1048573,1724413}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
