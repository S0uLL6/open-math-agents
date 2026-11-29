import SeedBudget.SevenTableParts.Part1040

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc7326 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241,131071,388111,524287,862207}=true := by decide +kernel

theorem hc7327 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241,131071,388111,524287,1048573}=true := by decide +kernel

theorem hc7328 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241,131071,388111,524287,776221,862207}=true := by decide +kernel

theorem hc7329 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241,131071,388111,524287,776221,1048573}=true := by decide +kernel

theorem hc7330 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241,131071,388111,524287,862207,1048573}=true := by decide +kernel

theorem hc7331 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,9007,12241,131071,388111,524287,776221,862207,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
