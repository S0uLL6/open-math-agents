import SeedBudget.SevenTableParts.Part0442

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5064 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,6007,8191}=true := by decide +kernel

theorem hc5065 : searchClosed 49 12 {47,53,127,191,211,383,751,1531,2531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,1531,2531}) [{47,53,127,191,211,383,751,1531,2531},{47,53,127,191,211,383,751,1531,2531,6007},{47,53,127,191,211,383,751,1531,2531,8191},{47,53,127,191,211,383,751,1531,2531,6007,8191}] (by decide +kernel) ⟨hc5061,hc5062,hc5063,hc5064,True.intro⟩

theorem hc5066 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061}=true := by decide +kernel

theorem hc5067 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,4583}=true := by decide +kernel

theorem hc5068 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6007}=true := by decide +kernel

theorem hc5069 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6121}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
