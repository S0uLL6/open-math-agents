import SeedBudget.SevenTableParts.Part0440

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5052 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,8191}=true := by decide +kernel

theorem hc5053 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,4583,6007}=true := by decide +kernel

theorem hc5054 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,4583,8191}=true := by decide +kernel

theorem hc5055 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,6007,6143}=true := by decide +kernel

theorem hc5056 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,6007,8191}=true := by decide +kernel

theorem hc5057 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,6143,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
