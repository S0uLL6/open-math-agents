import SeedBudget.SevenTableParts.Part0338

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3600 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121,6781}=true := by decide +kernel

theorem hc3601 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6121,8191}=true := by decide +kernel

theorem hc3602 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6143,6781}=true := by decide +kernel

theorem hc3603 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6143,8191}=true := by decide +kernel

theorem hc3604 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6007,6781,8191}=true := by decide +kernel

theorem hc3605 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6121,6143,6781}=true := by decide +kernel

theorem hc3606 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6121,6143,8191}=true := by decide +kernel

theorem hc3607 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc3608 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,6143,6781,8191}=true := by decide +kernel

theorem hc3609 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6007,6121,6781}=true := by decide +kernel

theorem hc3610 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6007,6121,8191}=true := by decide +kernel

theorem hc3611 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6007,6781,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
