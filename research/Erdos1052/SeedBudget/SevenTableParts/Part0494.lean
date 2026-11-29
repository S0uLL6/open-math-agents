import SeedBudget.SevenTableParts.Part0493

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5640 : searchClosed 48 13 {47,53,127,191,211,383,421,1531}=true := by decide +kernel

theorem hc5641 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,4583}=true := by decide +kernel

theorem hc5642 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,5051}=true := by decide +kernel

theorem hc5643 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,6143}=true := by decide +kernel

theorem hc5644 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,8191}=true := by decide +kernel

theorem hc5645 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,4583,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
