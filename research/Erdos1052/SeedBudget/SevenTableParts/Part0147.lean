import SeedBudget.SevenTableParts.Part0146

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2532 : searchClosed 45 16 {47,53,71,211,281,421,1123,8191,16381}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,281,421,1123,8191,16381}) [{47,53,71,211,281,421,1123,8191,16381},{47,53,71,211,281,421,1123,8191,16381,119563},{47,53,71,211,281,421,1123,8191,16381,131071},{47,53,71,211,281,421,1123,8191,16381,119563,131071}] (by decide +kernel) ⟨hc2528,hc2529,hc2530,hc2531,True.intro⟩

theorem hc2533 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381,53887}=true := by decide +kernel

theorem hc2534 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381,53887,107773}=true := by decide +kernel

theorem hc2535 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381,53887,131071}=true := by decide +kernel

theorem hc2536 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381,53887,107773,131071}=true := by decide +kernel

theorem hc2537 : searchClosed 45 16 {47,53,71,211,281,421,1123,8191,16381,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,281,421,1123,8191,16381,53887}) [{47,53,71,211,281,421,1123,8191,16381,53887},{47,53,71,211,281,421,1123,8191,16381,53887,107773},{47,53,71,211,281,421,1123,8191,16381,53887,131071},{47,53,71,211,281,421,1123,8191,16381,53887,107773,131071}] (by decide +kernel) ⟨hc2533,hc2534,hc2535,hc2536,True.intro⟩

theorem hc2538 : searchClosed 46 15 {47,53,71,211,281,421,1123,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,281,421,1123,8191,16381}) [{47,53,71,211,281,421,1123,8191,16381},{47,53,71,211,281,421,1123,8191,16381,53887}] (by decide +kernel) ⟨hc2532,hc2537,True.intro⟩

theorem hc2539 : searchClosed 47 14 {47,53,71,211,281,421,1123,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,281,421,1123,8191,16381}) [{47,53,71,211,281,421,1123,8191,16381}] (by decide +kernel) ⟨hc2538,True.intro⟩

theorem hc2540 : searchClosed 48 13 {47,53,71,211,281,421,1123,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,281,421,1123,8191}) [{47,53,71,211,281,421,1123,8191},{47,53,71,211,281,421,1123,8191,16381}] (by decide +kernel) ⟨hc2527,hc2539,True.intro⟩

theorem hc2541 : searchClosed 49 12 {47,53,71,211,281,421,1123}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,281,421,1123}) [{47,53,71,211,281,421,1123},{47,53,71,211,281,421,1123,8191}] (by decide +kernel) ⟨hc2515,hc2540,True.intro⟩

theorem hc2542 : searchClosed 50 11 {47,53,71,211,281,421,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,281,421,1123}) [{47,53,71,211,281,421,1123}] (by decide +kernel) ⟨hc2541,True.intro⟩

theorem hc2543 : searchClosed 51 10 {47,53,71,211,281,421}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,281,421}) [{47,53,71,211,281,421},{47,53,71,211,281,421,1123}] (by decide +kernel) ⟨hc2510,hc2542,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
