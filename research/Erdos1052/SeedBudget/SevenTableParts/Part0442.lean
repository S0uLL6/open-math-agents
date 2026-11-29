import SeedBudget.SevenTableParts.Part0441

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5058 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,4583,6007,8191}=true := by decide +kernel

theorem hc5059 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,6007,6143,8191}=true := by decide +kernel

theorem hc5060 : searchClosed 49 12 {47,53,127,191,211,383,751,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,1531}) [{47,53,127,191,211,383,751,1531},{47,53,127,191,211,383,751,1531,4583},{47,53,127,191,211,383,751,1531,6007},{47,53,127,191,211,383,751,1531,6143},{47,53,127,191,211,383,751,1531,8191},{47,53,127,191,211,383,751,1531,4583,6007},{47,53,127,191,211,383,751,1531,4583,8191},{47,53,127,191,211,383,751,1531,6007,6143},{47,53,127,191,211,383,751,1531,6007,8191},{47,53,127,191,211,383,751,1531,6143,8191},{47,53,127,191,211,383,751,1531,4583,6007,8191},{47,53,127,191,211,383,751,1531,6007,6143,8191}] (by decide +kernel) ⟨hc5048,hc5049,hc5050,hc5051,hc5052,hc5053,hc5054,hc5055,hc5056,hc5057,hc5058,hc5059,True.intro⟩

theorem hc5061 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531}=true := by decide +kernel

theorem hc5062 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,6007}=true := by decide +kernel

theorem hc5063 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
