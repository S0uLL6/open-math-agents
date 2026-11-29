import SeedBudget.SevenTableParts.Part0473

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5412 : searchClosed 45 16 {47,53,127,191,211,281,383,1123,1531,8191}=true := by decide +kernel

theorem hc5413 : searchClosed 45 16 {47,53,127,191,211,281,383,1123,1531,8191,48991}=true := by decide +kernel

theorem hc5414 : searchClosed 44 17 {47,53,127,191,211,281,383,1123,1531,8191,53593}=true := by decide +kernel

theorem hc5415 : searchClosed 44 17 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185}=true := by decide +kernel

theorem hc5416 : searchClosed 44 17 {47,53,127,191,211,281,383,1123,1531,8191,53593,131071}=true := by decide +kernel

theorem hc5417 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185,131071,143743}=true := by decide +kernel

theorem hc5418 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185,131071,195967}=true := by decide +kernel

theorem hc5419 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185,131071,262111}=true := by decide +kernel

theorem hc5420 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185,131071,143743,195967}=true := by decide +kernel

theorem hc5421 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185,131071,143743,262111}=true := by decide +kernel

theorem hc5422 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185,131071,195967,262111}=true := by decide +kernel

theorem hc5423 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,8191,53593,107185,131071,143743,195967,262111}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
