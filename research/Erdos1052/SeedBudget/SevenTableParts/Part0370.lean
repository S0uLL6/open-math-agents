import SeedBudget.SevenTableParts.Part0369

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4020 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061}=true := by decide +kernel

theorem hc4021 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6121}=true := by decide +kernel

theorem hc4022 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6143}=true := by decide +kernel

theorem hc4023 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6737}=true := by decide +kernel

theorem hc4024 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,8191}=true := by decide +kernel

theorem hc4025 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4026 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6121,6737}=true := by decide +kernel

theorem hc4027 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4028 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6143,8191}=true := by decide +kernel

theorem hc4029 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6737,8191}=true := by decide +kernel

theorem hc4030 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc4031 : searchClosed 48 13 {47,53,127,211,281,383,1123,1531,3061,6121,6737,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
