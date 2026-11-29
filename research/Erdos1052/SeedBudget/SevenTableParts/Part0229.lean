import SeedBudget.SevenTableParts.Part0228

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3071s1 : searchClosed 40 21 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071,524287,1048573,1163263}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
