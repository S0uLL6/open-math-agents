import SeedBudget.SevenTableParts.Part1601

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9168 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,1048447}=true := by decide +kernel
theorem hc9169 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,1048573}=true := by decide +kernel
theorem hc9170 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,783421,862207}=true := by decide +kernel
theorem hc9171 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,783421,948091}=true := by decide +kernel
theorem hc9172 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,783421,1048447}=true := by decide +kernel
theorem hc9173 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,783421,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
