import SeedBudget.SevenTableParts.Part0459

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5232 : searchClosed 48 13 {47,53,127,191,211,421,563,2251,8191}=true := by decide +kernel

theorem hc5233 : searchClosed 48 13 {47,53,127,191,211,421,563,2251,4583,8191}=true := by decide +kernel

theorem hc5234 : searchClosed 48 13 {47,53,127,191,211,421,563,2251,5051,8191}=true := by decide +kernel

theorem hc5235 : searchClosed 48 13 {47,53,127,191,211,421,563,2251,6143,8191}=true := by decide +kernel

theorem hc5236 : searchClosed 49 12 {47,53,127,191,211,421,563,2251}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,563,2251}) [{47,53,127,191,211,421,563,2251},{47,53,127,191,211,421,563,2251,4583},{47,53,127,191,211,421,563,2251,5051},{47,53,127,191,211,421,563,2251,6143},{47,53,127,191,211,421,563,2251,8191},{47,53,127,191,211,421,563,2251,4583,8191},{47,53,127,191,211,421,563,2251,5051,8191},{47,53,127,191,211,421,563,2251,6143,8191}] (by decide +kernel) ⟨hc5228,hc5229,hc5230,hc5231,hc5232,hc5233,hc5234,hc5235,True.intro⟩

theorem hc5237 : searchClosed 50 11 {47,53,127,191,211,421,563}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421,563}) [{47,53,127,191,211,421,563},{47,53,127,191,211,421,563,2251}] (by decide +kernel) ⟨hc5227,hc5236,True.intro⟩

theorem hc5238 : searchClosed 48 13 {47,53,127,191,211,421,563,1523}=true := by decide +kernel

theorem hc5239 : searchClosed 48 13 {47,53,127,191,211,421,563,1523,6091}=true := by decide +kernel

theorem hc5240 : searchClosed 48 13 {47,53,127,191,211,421,563,1523,8191}=true := by decide +kernel

theorem hc5241 : searchClosed 48 13 {47,53,127,191,211,421,563,1523,6091,8191}=true := by decide +kernel

theorem hc5242 : searchClosed 49 12 {47,53,127,191,211,421,563,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,563,1523}) [{47,53,127,191,211,421,563,1523},{47,53,127,191,211,421,563,1523,6091},{47,53,127,191,211,421,563,1523,8191},{47,53,127,191,211,421,563,1523,6091,8191}] (by decide +kernel) ⟨hc5238,hc5239,hc5240,hc5241,True.intro⟩

theorem hc5243 : searchClosed 48 13 {47,53,127,191,211,421,563,1523,2251}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
