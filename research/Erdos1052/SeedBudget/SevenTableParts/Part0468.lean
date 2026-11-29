import SeedBudget.SevenTableParts.Part0467

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5340 : searchClosed 48 13 {47,53,127,191,211,421,761,6143}=true := by decide +kernel

theorem hc5341 : searchClosed 48 13 {47,53,127,191,211,421,761,8191}=true := by decide +kernel

theorem hc5342 : searchClosed 48 13 {47,53,127,191,211,421,761,4583,8191}=true := by decide +kernel

theorem hc5343 : searchClosed 48 13 {47,53,127,191,211,421,761,5051,8191}=true := by decide +kernel

theorem hc5344 : searchClosed 48 13 {47,53,127,191,211,421,761,6143,8191}=true := by decide +kernel

theorem hc5345 : searchClosed 49 12 {47,53,127,191,211,421,761}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,761}) [{47,53,127,191,211,421,761},{47,53,127,191,211,421,761,4583},{47,53,127,191,211,421,761,5051},{47,53,127,191,211,421,761,6143},{47,53,127,191,211,421,761,8191},{47,53,127,191,211,421,761,4583,8191},{47,53,127,191,211,421,761,5051,8191},{47,53,127,191,211,421,761,6143,8191}] (by decide +kernel) ⟨hc5337,hc5338,hc5339,hc5340,hc5341,hc5342,hc5343,hc5344,True.intro⟩

theorem hc5346 : searchClosed 50 11 {47,53,127,191,211,421,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421,761}) [{47,53,127,191,211,421,761}] (by decide +kernel) ⟨hc5345,True.intro⟩

theorem hc5347 : searchClosed 51 10 {47,53,127,191,211,421,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,421,761}) [{47,53,127,191,211,421,761}] (by decide +kernel) ⟨hc5346,True.intro⟩

theorem hc5348 : searchClosed 48 13 {47,53,127,191,211,421,563,761}=true := by decide +kernel

theorem hc5349 : searchClosed 48 13 {47,53,127,191,211,421,563,761,8191}=true := by decide +kernel

theorem hc5350 : searchClosed 49 12 {47,53,127,191,211,421,563,761}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,563,761}) [{47,53,127,191,211,421,563,761},{47,53,127,191,211,421,563,761,8191}] (by decide +kernel) ⟨hc5348,hc5349,True.intro⟩

theorem hc5351 : searchClosed 49 12 {47,53,127,191,211,421,563,761,2251}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
