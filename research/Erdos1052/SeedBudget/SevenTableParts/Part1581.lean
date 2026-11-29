import SeedBudget.SevenTableParts.Part1580

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9012 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,783421,948091}=true := by decide +kernel
theorem hc9013 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,783421,1048447}=true := by decide +kernel
theorem hc9014 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,862207,1048447}=true := by decide +kernel
theorem hc9015 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,948091,1048447}=true := by decide +kernel
theorem hc9016 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,783421,862207,1048447}=true := by decide +kernel
theorem hc9017 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,783421,948091,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
