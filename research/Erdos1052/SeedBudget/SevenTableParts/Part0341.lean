import SeedBudget.SevenTableParts.Part0340

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3624 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6007}=true := by decide +kernel

theorem hc3625 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6091}=true := by decide +kernel

theorem hc3626 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6121}=true := by decide +kernel

theorem hc3627 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,8191}=true := by decide +kernel

theorem hc3628 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6007,6091}=true := by decide +kernel

theorem hc3629 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6007,6121}=true := by decide +kernel

theorem hc3630 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6007,8191}=true := by decide +kernel

theorem hc3631 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc3632 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc3633 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc3634 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6007,6091,6121}=true := by decide +kernel

theorem hc3635 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,6007,6091,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
