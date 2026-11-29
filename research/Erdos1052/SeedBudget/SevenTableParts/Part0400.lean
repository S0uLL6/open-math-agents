import SeedBudget.SevenTableParts.Part0399

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4512 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6007,6091,6121}=true := by decide +kernel

theorem hc4513 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6007,6091,6143}=true := by decide +kernel

theorem hc4514 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6007,6091,8191}=true := by decide +kernel

theorem hc4515 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6007,6121,6143}=true := by decide +kernel

theorem hc4516 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc4517 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6007,6143,8191}=true := by decide +kernel

theorem hc4518 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6091,6121,6143}=true := by decide +kernel

theorem hc4519 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6091,6121,8191}=true := by decide +kernel

theorem hc4520 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6091,6143,8191}=true := by decide +kernel

theorem hc4521 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc4522 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,5051,6007,6091,6121}=true := by decide +kernel

theorem hc4523 : searchClosed 48 13 {47,53,127,211,383,421,751,1523,1531,3061,5051,6007,6091,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
