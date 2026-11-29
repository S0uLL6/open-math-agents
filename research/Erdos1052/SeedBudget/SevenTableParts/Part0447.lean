import SeedBudget.SevenTableParts.Part0446

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5091 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,4583,6121,8191}=true := by decide +kernel

theorem hc5092 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6007,6121,6143}=true := by decide +kernel

theorem hc5093 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6007,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
