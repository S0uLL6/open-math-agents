import SeedBudget.SevenTableParts.Part0145

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2520 : searchClosed 45 16 {47,53,71,211,281,421,1123,8191}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,281,421,1123,8191}) [{47,53,71,211,281,421,1123,8191},{47,53,71,211,281,421,1123,8191,119563},{47,53,71,211,281,421,1123,8191,131071},{47,53,71,211,281,421,1123,8191,119563,131071}] (by decide +kernel) ⟨hc2516,hc2517,hc2518,hc2519,True.intro⟩

theorem hc2521 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,53887}=true := by decide +kernel

theorem hc2522 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,53887,107773}=true := by decide +kernel

theorem hc2523 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,53887,131071}=true := by decide +kernel

theorem hc2524 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,53887,107773,131071}=true := by decide +kernel

theorem hc2525 : searchClosed 45 16 {47,53,71,211,281,421,1123,8191,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,281,421,1123,8191,53887}) [{47,53,71,211,281,421,1123,8191,53887},{47,53,71,211,281,421,1123,8191,53887,107773},{47,53,71,211,281,421,1123,8191,53887,131071},{47,53,71,211,281,421,1123,8191,53887,107773,131071}] (by decide +kernel) ⟨hc2521,hc2522,hc2523,hc2524,True.intro⟩

theorem hc2526 : searchClosed 46 15 {47,53,71,211,281,421,1123,8191}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,281,421,1123,8191}) [{47,53,71,211,281,421,1123,8191},{47,53,71,211,281,421,1123,8191,53887}] (by decide +kernel) ⟨hc2520,hc2525,True.intro⟩

theorem hc2527 : searchClosed 47 14 {47,53,71,211,281,421,1123,8191}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,281,421,1123,8191}) [{47,53,71,211,281,421,1123,8191}] (by decide +kernel) ⟨hc2526,True.intro⟩

theorem hc2528 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381}=true := by decide +kernel

theorem hc2529 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381,119563}=true := by decide +kernel

theorem hc2530 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381,131071}=true := by decide +kernel

theorem hc2531 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,16381,119563,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
