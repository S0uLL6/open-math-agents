import SeedBudget.SevenTableParts.Part0458

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5220 : searchClosed 48 13 {47,53,127,191,211,421,563,4583}=true := by decide +kernel

theorem hc5221 : searchClosed 48 13 {47,53,127,191,211,421,563,5051}=true := by decide +kernel

theorem hc5222 : searchClosed 48 13 {47,53,127,191,211,421,563,6143}=true := by decide +kernel

theorem hc5223 : searchClosed 48 13 {47,53,127,191,211,421,563,8191}=true := by decide +kernel

theorem hc5224 : searchClosed 48 13 {47,53,127,191,211,421,563,4583,8191}=true := by decide +kernel

theorem hc5225 : searchClosed 48 13 {47,53,127,191,211,421,563,5051,8191}=true := by decide +kernel

theorem hc5226 : searchClosed 48 13 {47,53,127,191,211,421,563,6143,8191}=true := by decide +kernel

theorem hc5227 : searchClosed 49 12 {47,53,127,191,211,421,563}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,563}) [{47,53,127,191,211,421,563},{47,53,127,191,211,421,563,4583},{47,53,127,191,211,421,563,5051},{47,53,127,191,211,421,563,6143},{47,53,127,191,211,421,563,8191},{47,53,127,191,211,421,563,4583,8191},{47,53,127,191,211,421,563,5051,8191},{47,53,127,191,211,421,563,6143,8191}] (by decide +kernel) ⟨hc5219,hc5220,hc5221,hc5222,hc5223,hc5224,hc5225,hc5226,True.intro⟩

theorem hc5228 : searchClosed 48 13 {47,53,127,191,211,421,563,2251}=true := by decide +kernel

theorem hc5229 : searchClosed 48 13 {47,53,127,191,211,421,563,2251,4583}=true := by decide +kernel

theorem hc5230 : searchClosed 48 13 {47,53,127,191,211,421,563,2251,5051}=true := by decide +kernel

theorem hc5231 : searchClosed 48 13 {47,53,127,191,211,421,563,2251,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
