import SeedBudget.SevenTableParts.Part0384

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4296 : searchClosed 48 13 {47,53,127,211,383,421,751,5051,6007}=true := by decide +kernel

theorem hc4297 : searchClosed 48 13 {47,53,127,211,383,421,751,5051,6143}=true := by decide +kernel

theorem hc4298 : searchClosed 48 13 {47,53,127,211,383,421,751,5051,8191}=true := by decide +kernel

theorem hc4299 : searchClosed 48 13 {47,53,127,211,383,421,751,6007,6143}=true := by decide +kernel

theorem hc4300 : searchClosed 48 13 {47,53,127,211,383,421,751,6007,7577}=true := by decide +kernel

theorem hc4301 : searchClosed 48 13 {47,53,127,211,383,421,751,6007,8191}=true := by decide +kernel

theorem hc4302 : searchClosed 48 13 {47,53,127,211,383,421,751,6143,8191}=true := by decide +kernel

theorem hc4303 : searchClosed 48 13 {47,53,127,211,383,421,751,7577,8191}=true := by decide +kernel

theorem hc4304 : searchClosed 48 13 {47,53,127,211,383,421,751,5051,6007,6143}=true := by decide +kernel

theorem hc4305 : searchClosed 48 13 {47,53,127,211,383,421,751,5051,6007,8191}=true := by decide +kernel

theorem hc4306 : searchClosed 48 13 {47,53,127,211,383,421,751,5051,6143,8191}=true := by decide +kernel

theorem hc4307 : searchClosed 48 13 {47,53,127,211,383,421,751,6007,6143,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
