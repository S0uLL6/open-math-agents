import SeedBudget.SevenTableParts.Part0359

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3876 : searchClosed 50 11 {47,53,127,211,383,751,1531}=true := by decide +kernel

theorem hc3877 : searchClosed 49 12 {47,53,127,211,383,751,1151,1531}=true := by decide +kernel

theorem hc3878 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,4603,6007}=true := by decide +kernel

theorem hc3879 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,4603,6121}=true := by decide +kernel

theorem hc3880 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,4603,8191}=true := by decide +kernel

theorem hc3881 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,6007,6121}=true := by decide +kernel

theorem hc3882 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,6007,8191}=true := by decide +kernel

theorem hc3883 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,6121,8191}=true := by decide +kernel

theorem hc3884 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,4603,6007,6121}=true := by decide +kernel

theorem hc3885 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,4603,6007,8191}=true := by decide +kernel

theorem hc3886 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,4603,6121,8191}=true := by decide +kernel

theorem hc3887 : searchClosed 48 13 {47,53,127,211,383,751,1151,1531,3061,6007,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
