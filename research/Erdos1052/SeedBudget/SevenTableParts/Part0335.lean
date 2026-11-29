import SeedBudget.SevenTableParts.Part0334

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3552 : searchClosed 50 11 {47,53,127,191,383,563}=true := by decide +kernel

theorem hc3553 : searchClosed 49 12 {47,53,127,191,383,563,1531}=true := by decide +kernel

theorem hc3554 : searchClosed 49 12 {47,53,127,191,383,563,1531,2251}=true := by decide +kernel

theorem hc3555 : searchClosed 49 12 {47,53,127,191,383,563,1531,3061}=true := by decide +kernel

theorem hc3556 : searchClosed 49 12 {47,53,127,191,383,563,1531,3391}=true := by decide +kernel

theorem hc3557 : searchClosed 49 12 {47,53,127,191,383,563,1531,2251,3061}=true := by decide +kernel

theorem hc3558 : searchClosed 49 12 {47,53,127,191,383,563,1531,2251,3391}=true := by decide +kernel

theorem hc3559 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391}=true := by decide +kernel

theorem hc3560 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391,6121}=true := by decide +kernel

theorem hc3561 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391,6781}=true := by decide +kernel

theorem hc3562 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391,8191}=true := by decide +kernel

theorem hc3563 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391,6121,6781}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
