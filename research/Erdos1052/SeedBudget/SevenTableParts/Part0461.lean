import SeedBudget.SevenTableParts.Part0460

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5244 : searchClosed 48 13 {47,53,127,191,211,421,563,1523,2251,6091}=true := by decide +kernel

theorem hc5245 : searchClosed 48 13 {47,53,127,191,211,421,563,1523,2251,8191}=true := by decide +kernel

theorem hc5246 : searchClosed 48 13 {47,53,127,191,211,421,563,1523,2251,6091,8191}=true := by decide +kernel

theorem hc5247 : searchClosed 49 12 {47,53,127,191,211,421,563,1523,2251}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,563,1523,2251}) [{47,53,127,191,211,421,563,1523,2251},{47,53,127,191,211,421,563,1523,2251,6091},{47,53,127,191,211,421,563,1523,2251,8191},{47,53,127,191,211,421,563,1523,2251,6091,8191}] (by decide +kernel) ⟨hc5243,hc5244,hc5245,hc5246,True.intro⟩

theorem hc5248 : searchClosed 50 11 {47,53,127,191,211,421,563,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421,563,1523}) [{47,53,127,191,211,421,563,1523},{47,53,127,191,211,421,563,1523,2251}] (by decide +kernel) ⟨hc5242,hc5247,True.intro⟩

theorem hc5249 : searchClosed 51 10 {47,53,127,191,211,421,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,421,563}) [{47,53,127,191,211,421,563},{47,53,127,191,211,421,563,1523}] (by decide +kernel) ⟨hc5237,hc5248,True.intro⟩

theorem hc5250 : searchClosed 48 13 {47,53,127,191,211,421,751}=true := by decide +kernel

theorem hc5251 : searchClosed 48 13 {47,53,127,191,211,421,751,4583}=true := by decide +kernel

theorem hc5252 : searchClosed 48 13 {47,53,127,191,211,421,751,5051}=true := by decide +kernel

theorem hc5253 : searchClosed 48 13 {47,53,127,191,211,421,751,6007}=true := by decide +kernel

theorem hc5254 : searchClosed 48 13 {47,53,127,191,211,421,751,6143}=true := by decide +kernel

theorem hc5255 : searchClosed 48 13 {47,53,127,191,211,421,751,7577}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
