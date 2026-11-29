import SeedBudget.SevenTableParts.Part0376

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4164 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,5051,6121}=true := by decide +kernel

theorem hc4165 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,5051,6143}=true := by decide +kernel

theorem hc4166 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,5051,8191}=true := by decide +kernel

theorem hc4167 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4168 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,6121,7577}=true := by decide +kernel

theorem hc4169 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4170 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,6143,8191}=true := by decide +kernel

theorem hc4171 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,7577,8191}=true := by decide +kernel

theorem hc4172 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,5051,6121,6143}=true := by decide +kernel

theorem hc4173 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,5051,6121,8191}=true := by decide +kernel

theorem hc4174 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,5051,6143,8191}=true := by decide +kernel

theorem hc4175 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,6121,6143,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
