import SeedBudget.SevenTableParts.Part0505

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5691 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,6143,8191,12241}=true := by decide +kernel

theorem hc5692 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,6143,8191,16381}=true := by decide +kernel

theorem hc5693 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,6143,8191,12241,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
