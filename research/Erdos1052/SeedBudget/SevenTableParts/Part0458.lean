import SeedBudget.SevenTableParts.Part0457

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5208 : searchClosed 48 13 {47,53,127,191,211,421,1523,5051,6091}=true := by decide +kernel

theorem hc5209 : searchClosed 48 13 {47,53,127,191,211,421,1523,5051,8191}=true := by decide +kernel

theorem hc5210 : searchClosed 48 13 {47,53,127,191,211,421,1523,6091,6143}=true := by decide +kernel

theorem hc5211 : searchClosed 48 13 {47,53,127,191,211,421,1523,6091,8191}=true := by decide +kernel

theorem hc5212 : searchClosed 48 13 {47,53,127,191,211,421,1523,6143,8191}=true := by decide +kernel

theorem hc5213 : searchClosed 48 13 {47,53,127,191,211,421,1523,4583,6091,8191}=true := by decide +kernel

theorem hc5214 : searchClosed 48 13 {47,53,127,191,211,421,1523,5051,6091,8191}=true := by decide +kernel

theorem hc5215 : searchClosed 48 13 {47,53,127,191,211,421,1523,6091,6143,8191}=true := by decide +kernel

theorem hc5216 : searchClosed 49 12 {47,53,127,191,211,421,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,1523}) [{47,53,127,191,211,421,1523},{47,53,127,191,211,421,1523,4583},{47,53,127,191,211,421,1523,5051},{47,53,127,191,211,421,1523,6091},{47,53,127,191,211,421,1523,6143},{47,53,127,191,211,421,1523,8191},{47,53,127,191,211,421,1523,4583,6091},{47,53,127,191,211,421,1523,4583,8191},{47,53,127,191,211,421,1523,5051,6091},{47,53,127,191,211,421,1523,5051,8191},{47,53,127,191,211,421,1523,6091,6143},{47,53,127,191,211,421,1523,6091,8191},{47,53,127,191,211,421,1523,6143,8191},{47,53,127,191,211,421,1523,4583,6091,8191},{47,53,127,191,211,421,1523,5051,6091,8191},{47,53,127,191,211,421,1523,6091,6143,8191}] (by decide +kernel) ⟨hc5200,hc5201,hc5202,hc5203,hc5204,hc5205,hc5206,hc5207,hc5208,hc5209,hc5210,hc5211,hc5212,hc5213,hc5214,hc5215,True.intro⟩

theorem hc5217 : searchClosed 50 11 {47,53,127,191,211,421,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421,1523}) [{47,53,127,191,211,421,1523}] (by decide +kernel) ⟨hc5216,True.intro⟩

theorem hc5218 : searchClosed 51 10 {47,53,127,191,211,421}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421},{47,53,127,191,211,421,1151},{47,53,127,191,211,421,1523}] (by decide +kernel) ⟨hc5198,hc5199,hc5217,True.intro⟩

theorem hc5219 : searchClosed 48 13 {47,53,127,191,211,421,563}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
