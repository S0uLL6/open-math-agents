import SeedBudget.SevenTableParts.Part1587

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9036 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,1048447,1048573}=true := by decide +kernel
theorem hc9037 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1048573}=true := by decide +kernel
theorem hc9038 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1048573,1566847}=true := by decide +kernel
theorem hc9039 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1048573,1724413}=true := by decide +kernel
theorem hc9040 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1048573,2096893}=true := by decide +kernel
theorem hc9041 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,524287,862207,1048447,1048573,1566847,1724413}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
