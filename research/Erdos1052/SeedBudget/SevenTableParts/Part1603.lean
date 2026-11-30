import SeedBudget.SevenTableParts.Part1602

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9174 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,862207,1048447}=true := by decide +kernel
theorem hc9175 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,862207,1048573}=true := by decide +kernel
theorem hc9176 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,948091,1048447}=true := by decide +kernel
theorem hc9177 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,948091,1048573}=true := by decide +kernel
theorem hc9178 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,1048447,1048573}=true := by decide +kernel
theorem hc9179 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,391711,524287,783421,862207,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
