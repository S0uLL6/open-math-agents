import SeedBudget.SevenTableParts.Part0450

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5112 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,8191}=true := by decide +kernel

theorem hc5113 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,6007,6091}=true := by decide +kernel

theorem hc5114 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,6007,8191}=true := by decide +kernel

theorem hc5115 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,6091,8191}=true := by decide +kernel

theorem hc5116 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,6007,6091,8191}=true := by decide +kernel

theorem hc5117 : searchClosed 49 12 {47,53,127,191,211,383,751,1523,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,1523,1531}) [{47,53,127,191,211,383,751,1523,1531},{47,53,127,191,211,383,751,1523,1531,6007},{47,53,127,191,211,383,751,1523,1531,6091},{47,53,127,191,211,383,751,1523,1531,8191},{47,53,127,191,211,383,751,1523,1531,6007,6091},{47,53,127,191,211,383,751,1523,1531,6007,8191},{47,53,127,191,211,383,751,1523,1531,6091,8191},{47,53,127,191,211,383,751,1523,1531,6007,6091,8191}] (by decide +kernel) ⟨hc5109,hc5110,hc5111,hc5112,hc5113,hc5114,hc5115,hc5116,True.intro⟩

theorem hc5118 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061}=true := by decide +kernel

theorem hc5119 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6007}=true := by decide +kernel

theorem hc5120 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6091}=true := by decide +kernel

theorem hc5121 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6121}=true := by decide +kernel

theorem hc5122 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,8191}=true := by decide +kernel

theorem hc5123 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,3061,6007,6091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
