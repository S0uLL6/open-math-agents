import SeedBudget.SevenTableParts.Part0465

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5316 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6007,6143}=true := by decide +kernel

theorem hc5317 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6007,8191}=true := by decide +kernel

theorem hc5318 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6091,6143}=true := by decide +kernel

theorem hc5319 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6091,8191}=true := by decide +kernel

theorem hc5320 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6143,8191}=true := by decide +kernel

theorem hc5321 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,4583,6007,6091}=true := by decide +kernel

theorem hc5322 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,4583,6007,8191}=true := by decide +kernel

theorem hc5323 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,4583,6091,8191}=true := by decide +kernel

theorem hc5324 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,5051,6007,6091}=true := by decide +kernel

theorem hc5325 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,5051,6007,8191}=true := by decide +kernel

theorem hc5326 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,5051,6091,8191}=true := by decide +kernel

theorem hc5327 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6007,6091,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
