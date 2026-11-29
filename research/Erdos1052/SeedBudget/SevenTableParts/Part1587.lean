import SeedBudget.SevenTableParts.Part1586

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9033 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048573}=true := by decide +kernel
theorem hc9034 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,948091,1048447}=true := by decide +kernel
theorem hc9035 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,948091,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
