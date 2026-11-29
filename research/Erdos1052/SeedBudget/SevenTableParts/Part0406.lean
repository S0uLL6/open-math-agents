import SeedBudget.SevenTableParts.Part0405

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4596 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6007}=true := by decide +kernel

theorem hc4597 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6121}=true := by decide +kernel

theorem hc4598 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6143}=true := by decide +kernel

theorem hc4599 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,8191}=true := by decide +kernel

theorem hc4600 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,5051,6007}=true := by decide +kernel

theorem hc4601 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,5051,6121}=true := by decide +kernel

theorem hc4602 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,5051,8191}=true := by decide +kernel

theorem hc4603 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6007,6121}=true := by decide +kernel

theorem hc4604 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6007,6143}=true := by decide +kernel

theorem hc4605 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6007,8191}=true := by decide +kernel

theorem hc4606 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4607 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
