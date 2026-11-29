import SeedBudget.SevenTableParts.Part0257

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3204 : searchClosed 36 25 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,1163263,25083391}=true := by decide +kernel

theorem hc3205 : searchClosed 36 25 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,1163263,33548287}=true := by decide +kernel

theorem hc3206 : searchClosed 36 25 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,1163263,25083391,33548287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
