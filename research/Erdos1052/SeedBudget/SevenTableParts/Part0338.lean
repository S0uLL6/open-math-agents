import SeedBudget.SevenTableParts.Part0337

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3588 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6781}=true := by decide +kernel

theorem hc3589 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,8191}=true := by decide +kernel

theorem hc3590 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121}=true := by decide +kernel

theorem hc3591 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6143}=true := by decide +kernel

theorem hc3592 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6121,6143}=true := by decide +kernel

theorem hc3593 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6007,6121}=true := by decide +kernel

theorem hc3594 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6007,6781}=true := by decide +kernel

theorem hc3595 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6007,8191}=true := by decide +kernel

theorem hc3596 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6121,6781}=true := by decide +kernel

theorem hc3597 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6121,8191}=true := by decide +kernel

theorem hc3598 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6781,8191}=true := by decide +kernel

theorem hc3599 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
