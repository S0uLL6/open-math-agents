import SeedBudget.SevenTableParts.Part0447

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5094 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6007,6143,8191}=true := by decide +kernel

theorem hc5095 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc5096 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,4583,6007,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
