import SeedBudget.SevenTableParts.Part0497

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5670 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,8191}=true := by decide +kernel

theorem hc5671 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,10103}=true := by decide +kernel

theorem hc5672 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc5673 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc5674 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,10103,12241}=true := by decide +kernel

theorem hc5675 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,10103,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
