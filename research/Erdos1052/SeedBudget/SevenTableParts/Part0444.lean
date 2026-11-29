import SeedBudget.SevenTableParts.Part0443

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5070 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6143}=true := by decide +kernel

theorem hc5071 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,8191}=true := by decide +kernel

theorem hc5072 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,4583,6007}=true := by decide +kernel

theorem hc5073 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,4583,6121}=true := by decide +kernel

theorem hc5074 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,4583,8191}=true := by decide +kernel

theorem hc5075 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6007,6121}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
