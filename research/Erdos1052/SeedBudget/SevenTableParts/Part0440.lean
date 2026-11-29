import SeedBudget.SevenTableParts.Part0439

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5040 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,6091}=true := by decide +kernel

theorem hc5041 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,8191}=true := by decide +kernel

theorem hc5042 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,6007,6091}=true := by decide +kernel

theorem hc5043 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,6007,8191}=true := by decide +kernel

theorem hc5044 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,6091,8191}=true := by decide +kernel

theorem hc5045 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,6007,6091,8191}=true := by decide +kernel

theorem hc5046 : searchClosed 49 12 {47,53,127,191,211,383,751,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,1523}) [{47,53,127,191,211,383,751,1523},{47,53,127,191,211,383,751,1523,6007},{47,53,127,191,211,383,751,1523,6091},{47,53,127,191,211,383,751,1523,8191},{47,53,127,191,211,383,751,1523,6007,6091},{47,53,127,191,211,383,751,1523,6007,8191},{47,53,127,191,211,383,751,1523,6091,8191},{47,53,127,191,211,383,751,1523,6007,6091,8191}] (by decide +kernel) ⟨hc5038,hc5039,hc5040,hc5041,hc5042,hc5043,hc5044,hc5045,True.intro⟩

theorem hc5047 : searchClosed 50 11 {47,53,127,191,211,383,751,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,751,1523}) [{47,53,127,191,211,383,751,1523}] (by decide +kernel) ⟨hc5046,True.intro⟩

theorem hc5048 : searchClosed 48 13 {47,53,127,191,211,383,751,1531}=true := by decide +kernel

theorem hc5049 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,4583}=true := by decide +kernel

theorem hc5050 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,6007}=true := by decide +kernel

theorem hc5051 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
