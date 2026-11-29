import SeedBudget.SevenTableParts.Part1584

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9024 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447}=true := by decide +kernel
theorem hc9025 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1566847}=true := by decide +kernel
theorem hc9026 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1724413}=true := by decide +kernel
theorem hc9027 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,2096893}=true := by decide +kernel
theorem hc9028 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1566847,1724413}=true := by decide +kernel
theorem hc9029 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1566847,2096893}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
