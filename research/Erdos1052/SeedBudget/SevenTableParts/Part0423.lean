import SeedBudget.SevenTableParts.Part0422

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4800 : searchClosed 48 13 {47,53,127,191,211,1523,6091,6143,8191}=true := by decide +kernel

theorem hc4801 : searchClosed 49 12 {47,53,127,191,211,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,1523}) [{47,53,127,191,211,1523,4583},{47,53,127,191,211,1523,6091},{47,53,127,191,211,1523,6143},{47,53,127,191,211,1523,4583,6091},{47,53,127,191,211,1523,4583,8191},{47,53,127,191,211,1523,6091,6143},{47,53,127,191,211,1523,6091,8191},{47,53,127,191,211,1523,6143,8191},{47,53,127,191,211,1523,4583,6091,8191},{47,53,127,191,211,1523,6091,6143,8191}] (by decide +kernel) ⟨hc4791,hc4792,hc4793,hc4794,hc4795,hc4796,hc4797,hc4798,hc4799,hc4800,True.intro⟩

theorem hc4802 : searchClosed 49 12 {47,53,127,191,211,1523,2531}=true := by decide +kernel

theorem hc4803 : searchClosed 50 11 {47,53,127,191,211,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,1523}) [{47,53,127,191,211,1523},{47,53,127,191,211,1523,2531}] (by decide +kernel) ⟨hc4801,hc4802,True.intro⟩

theorem hc4804 : searchClosed 51 10 {47,53,127,191,211}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211}) [{47,53,127,191,211},{47,53,127,191,211,1151},{47,53,127,191,211,1523}] (by decide +kernel) ⟨hc4789,hc4790,hc4803,True.intro⟩

theorem hc4805 : searchClosed 49 12 {47,53,127,191,211,563}=true := by decide +kernel

theorem hc4806 : searchClosed 49 12 {47,53,127,191,211,563,2251}=true := by decide +kernel

theorem hc4807 : searchClosed 49 12 {47,53,127,191,211,563,2531}=true := by decide +kernel

theorem hc4808 : searchClosed 49 12 {47,53,127,191,211,563,2251,2531}=true := by decide +kernel

theorem hc4809 : searchClosed 50 11 {47,53,127,191,211,563}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,563}) [{47,53,127,191,211,563},{47,53,127,191,211,563,2251},{47,53,127,191,211,563,2531},{47,53,127,191,211,563,2251,2531}] (by decide +kernel) ⟨hc4805,hc4806,hc4807,hc4808,True.intro⟩

theorem hc4810 : searchClosed 49 12 {47,53,127,191,211,563,1523}=true := by decide +kernel

theorem hc4811 : searchClosed 49 12 {47,53,127,191,211,563,1523,2251}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
