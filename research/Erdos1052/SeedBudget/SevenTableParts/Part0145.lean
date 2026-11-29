import SeedBudget.SevenTableParts.Part0144

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2496 : searchClosed 42 19 {47,53,71,211,281,283,8191,262111}=true := close_split (k:=41) (L:=19) (P:={47,53,71,211,281,283,8191,262111}) [{47,53,71,211,281,283,8191,262111}] (by decide +kernel) ⟨hc2495,True.intro⟩

theorem hc2497 : searchClosed 43 18 {47,53,71,211,281,283,8191,262111}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,281,283,8191,262111}) [{47,53,71,211,281,283,8191,262111}] (by decide +kernel) ⟨hc2496,True.intro⟩

theorem hc2498 : searchClosed 44 17 {47,53,71,211,281,283,8191}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,281,283,8191}) [{47,53,71,211,281,283,8191},{47,53,71,211,281,283,8191,237163},{47,53,71,211,281,283,8191,262111}] (by decide +kernel) ⟨hc2471,hc2482,hc2497,True.intro⟩

theorem hc2499 : searchClosed 45 16 {47,53,71,211,281,283,8191}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,281,283,8191}) [{47,53,71,211,281,283,8191}] (by decide +kernel) ⟨hc2498,True.intro⟩

theorem hc2500 : searchClosed 46 15 {47,53,71,211,281,283,8191}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,281,283,8191}) [{47,53,71,211,281,283,8191}] (by decide +kernel) ⟨hc2499,True.intro⟩

theorem hc2501 : searchClosed 47 14 {47,53,71,211,281,283,8191}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,281,283,8191}) [{47,53,71,211,281,283,8191}] (by decide +kernel) ⟨hc2500,True.intro⟩

theorem hc2502 : searchClosed 48 13 {47,53,71,211,281,283,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,281,283,8191}) [{47,53,71,211,281,283,8191}] (by decide +kernel) ⟨hc2501,True.intro⟩

theorem hc2503 : searchClosed 49 12 {47,53,71,211,281,283}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283},{47,53,71,211,281,283,8191}] (by decide +kernel) ⟨hc2285,hc2502,True.intro⟩

theorem hc2504 : searchClosed 50 11 {47,53,71,211,281,283}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283}] (by decide +kernel) ⟨hc2503,True.intro⟩

theorem hc2505 : searchClosed 51 10 {47,53,71,211,281,283}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283}] (by decide +kernel) ⟨hc2504,True.intro⟩

theorem hc2506 : searchClosed 52 9 {47,53,71,211,281,283}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283}] (by decide +kernel) ⟨hc2505,True.intro⟩

theorem hc2507 : searchClosed 48 13 {47,53,71,211,281,421}=true := by decide +kernel

theorem hc2508 : searchClosed 48 13 {47,53,71,211,281,421,8191}=true := by decide +kernel

theorem hc2509 : searchClosed 49 12 {47,53,71,211,281,421}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,281,421}) [{47,53,71,211,281,421},{47,53,71,211,281,421,8191}] (by decide +kernel) ⟨hc2507,hc2508,True.intro⟩

theorem hc2510 : searchClosed 50 11 {47,53,71,211,281,421}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,281,421}) [{47,53,71,211,281,421}] (by decide +kernel) ⟨hc2509,True.intro⟩

theorem hc2511 : searchClosed 45 16 {47,53,71,211,281,421,1123}=true := by decide +kernel

theorem hc2512 : searchClosed 45 16 {47,53,71,211,281,421,1123,53887}=true := by decide +kernel

theorem hc2513 : searchClosed 46 15 {47,53,71,211,281,421,1123}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,281,421,1123}) [{47,53,71,211,281,421,1123},{47,53,71,211,281,421,1123,53887}] (by decide +kernel) ⟨hc2511,hc2512,True.intro⟩

theorem hc2514 : searchClosed 47 14 {47,53,71,211,281,421,1123}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,281,421,1123}) [{47,53,71,211,281,421,1123}] (by decide +kernel) ⟨hc2513,True.intro⟩

theorem hc2515 : searchClosed 48 13 {47,53,71,211,281,421,1123}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,281,421,1123}) [{47,53,71,211,281,421,1123}] (by decide +kernel) ⟨hc2514,True.intro⟩

theorem hc2516 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191}=true := by decide +kernel

theorem hc2517 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,119563}=true := by decide +kernel

theorem hc2518 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,131071}=true := by decide +kernel

theorem hc2519 : searchClosed 44 17 {47,53,71,211,281,421,1123,8191,119563,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
