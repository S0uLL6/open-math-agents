import SeedBudget.SevenTableParts.Part0311

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3264s1 : searchClosed 34 27 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,1163263,4194271,6152191,25083391,33548287,33554167,49217527,98435053}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
