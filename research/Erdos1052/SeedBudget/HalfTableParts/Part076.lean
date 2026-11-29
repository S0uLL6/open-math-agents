import SeedBudget.HalfTableParts.Part075

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1518 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1519 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc1520 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,53887}=true := by decide +kernel

theorem hc1521 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,53887,97927}=true := by decide +kernel

theorem hc1522 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,53887,107773}=true := by decide +kernel

theorem hc1523 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,53887,131071}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
