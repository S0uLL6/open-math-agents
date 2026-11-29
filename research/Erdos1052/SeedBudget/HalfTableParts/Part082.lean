import SeedBudget.HalfTableParts.Part081

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1560 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241,53887,97927}=true := by decide +kernel

theorem hc1561 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241,53887,107773}=true := by decide +kernel

theorem hc1562 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241,53887,131071}=true := by decide +kernel

theorem hc1563 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241,53887,97927,107773}=true := by decide +kernel

theorem hc1564 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241,53887,97927,131071}=true := by decide +kernel

theorem hc1565 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241,53887,107773,131071}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
