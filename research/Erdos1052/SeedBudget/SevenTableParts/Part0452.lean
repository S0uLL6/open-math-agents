import SeedBudget.SevenTableParts.Part0451

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5124 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6007,6121}=true := by decide +kernel

theorem hc5125 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6007,8191}=true := by decide +kernel

theorem hc5126 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc5127 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc5128 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc5129 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6007,6091,6121}=true := by decide +kernel

theorem hc5130 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6007,6091,8191}=true := by decide +kernel

theorem hc5131 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc5132 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6091,6121,8191}=true := by decide +kernel

theorem hc5133 : searchClosed 47 14 {47,53,127,191,211,383,751,1523,1531,3061,6007,6091,6121,8191}=true := by decide +kernel

theorem hc5134 : searchClosed 47 14 {47,53,127,191,211,383,751,1523,1531,3061,6007,6091,6121,8191,12241}=true := by decide +kernel

theorem hc5135 : searchClosed 47 14 {47,53,127,191,211,383,751,1523,1531,3061,6007,6091,6121,8191,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
