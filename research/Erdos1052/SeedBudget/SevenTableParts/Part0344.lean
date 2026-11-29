import SeedBudget.SevenTableParts.Part0343

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3660 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6121}=true := by decide +kernel

theorem hc3661 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6781}=true := by decide +kernel

theorem hc3662 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,8191}=true := by decide +kernel

theorem hc3663 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6007,6091}=true := by decide +kernel

theorem hc3664 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6007,6121}=true := by decide +kernel

theorem hc3665 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6007,6781}=true := by decide +kernel

theorem hc3666 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6007,8191}=true := by decide +kernel

theorem hc3667 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6091,6121}=true := by decide +kernel

theorem hc3668 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6091,6781}=true := by decide +kernel

theorem hc3669 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6091,8191}=true := by decide +kernel

theorem hc3670 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6121,6781}=true := by decide +kernel

theorem hc3671 : searchClosed 48 13 {47,53,127,191,383,751,1523,1531,3061,3391,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
