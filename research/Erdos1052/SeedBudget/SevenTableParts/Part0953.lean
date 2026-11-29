import SeedBudget.SevenTableParts.Part0952

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6756s1s1 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,107773,131071,524287,1048573,1719763}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
