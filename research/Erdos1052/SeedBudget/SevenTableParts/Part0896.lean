import SeedBudget.SevenTableParts.Part0895

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6652s1s1 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,107773,131071,144061,524287,1048573,1169683}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
