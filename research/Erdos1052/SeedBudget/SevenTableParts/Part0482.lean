import SeedBudget.SevenTableParts.Part0481

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5484 : searchClosed 47 14 {47,53,127,191,211,281,421,8191,13487}=true := by decide +kernel

theorem hc5485 : searchClosed 47 14 {47,53,127,191,211,281,421,8191,16381}=true := by decide +kernel

theorem hc5486 : searchClosed 47 14 {47,53,127,191,211,281,421,8191,10103,16381}=true := by decide +kernel

theorem hc5487 : searchClosed 47 14 {47,53,127,191,211,281,421,8191,13487,16381}=true := by decide +kernel

theorem hc5488 : searchClosed 48 13 {47,53,127,191,211,281,421,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,421,8191}) [{47,53,127,191,211,281,421,8191},{47,53,127,191,211,281,421,8191,10103},{47,53,127,191,211,281,421,8191,13487},{47,53,127,191,211,281,421,8191,16381},{47,53,127,191,211,281,421,8191,10103,16381},{47,53,127,191,211,281,421,8191,13487,16381}] (by decide +kernel) ⟨hc5482,hc5483,hc5484,hc5485,hc5486,hc5487,True.intro⟩

theorem hc5489 : searchClosed 48 13 {47,53,127,191,211,281,421,4583,8191}=true := by decide +kernel

theorem hc5490 : searchClosed 48 13 {47,53,127,191,211,281,421,5051,8191}=true := by decide +kernel

theorem hc5491 : searchClosed 48 13 {47,53,127,191,211,281,421,6143,8191}=true := by decide +kernel

theorem hc5492 : searchClosed 49 12 {47,53,127,191,211,281,421}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,421}) [{47,53,127,191,211,281,421},{47,53,127,191,211,281,421,4583},{47,53,127,191,211,281,421,5051},{47,53,127,191,211,281,421,6143},{47,53,127,191,211,281,421,8191},{47,53,127,191,211,281,421,4583,8191},{47,53,127,191,211,281,421,5051,8191},{47,53,127,191,211,281,421,6143,8191}] (by decide +kernel) ⟨hc5478,hc5479,hc5480,hc5481,hc5488,hc5489,hc5490,hc5491,True.intro⟩

theorem hc5493 : searchClosed 48 13 {47,53,127,191,211,281,421,3371}=true := by decide +kernel

theorem hc5494 : searchClosed 48 13 {47,53,127,191,211,281,421,3371,8191}=true := by decide +kernel

theorem hc5495 : searchClosed 49 12 {47,53,127,191,211,281,421,3371}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,421,3371}) [{47,53,127,191,211,281,421,3371},{47,53,127,191,211,281,421,3371,8191}] (by decide +kernel) ⟨hc5493,hc5494,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
