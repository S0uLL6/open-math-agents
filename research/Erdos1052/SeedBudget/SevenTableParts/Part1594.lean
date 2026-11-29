import SeedBudget.SevenTableParts.Part1593

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9090 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,524287,948091}=true := by decide +kernel
theorem hc9091 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,524287,1048447}=true := by decide +kernel
theorem hc9092 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,524287,1048573}=true := by decide +kernel
theorem hc9093 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,524287,776221,862207}=true := by decide +kernel
theorem hc9094 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,524287,776221,948091}=true := by decide +kernel
theorem hc9095 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,524287,776221,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
