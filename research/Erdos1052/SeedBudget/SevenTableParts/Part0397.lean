import SeedBudget.SevenTableParts.Part0396

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4464 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,6143}=true := by decide +kernel

theorem hc4465 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,8191}=true := by decide +kernel

theorem hc4466 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,5051,6007}=true := by decide +kernel

theorem hc4467 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,5051,6091}=true := by decide +kernel

theorem hc4468 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,5051,8191}=true := by decide +kernel

theorem hc4469 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,6007,6091}=true := by decide +kernel

theorem hc4470 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,6007,6143}=true := by decide +kernel

theorem hc4471 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,6007,8191}=true := by decide +kernel

theorem hc4472 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,6091,6143}=true := by decide +kernel

theorem hc4473 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,6091,8191}=true := by decide +kernel

theorem hc4474 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,6143,8191}=true := by decide +kernel

theorem hc4475 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,5051,6007,6091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
