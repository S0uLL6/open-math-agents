import SeedBudget.SevenTableParts.Part0151

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2592 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667,524287}=true := by decide +kernel

theorem hc2593 : searchClosed 43 18 {47,53,71,211,283,383,1531,3061,39667}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,283,383,1531,3061,39667}) [{47,53,71,211,283,383,1531,3061,39667},{47,53,71,211,283,383,1531,3061,39667,524287}] (by decide +kernel) ⟨hc2591,hc2592,True.intro⟩

theorem hc2594 : searchClosed 44 17 {47,53,71,211,283,383,1531,3061,39667}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,283,383,1531,3061,39667}) [{47,53,71,211,283,383,1531,3061,39667}] (by decide +kernel) ⟨hc2593,True.intro⟩

theorem hc2595 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667,79333}=true := by decide +kernel

theorem hc2596 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667,79333,524287}=true := by decide +kernel

theorem hc2597 : searchClosed 43 18 {47,53,71,211,283,383,1531,3061,39667,79333}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,283,383,1531,3061,39667,79333}) [{47,53,71,211,283,383,1531,3061,39667,79333},{47,53,71,211,283,383,1531,3061,39667,79333,524287}] (by decide +kernel) ⟨hc2595,hc2596,True.intro⟩

theorem hc2598 : searchClosed 44 17 {47,53,71,211,283,383,1531,3061,39667,79333}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,283,383,1531,3061,39667,79333}) [{47,53,71,211,283,383,1531,3061,39667,79333}] (by decide +kernel) ⟨hc2597,True.intro⟩

theorem hc2599 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667,131071}=true := by decide +kernel

theorem hc2600 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667,131071,524287}=true := by decide +kernel

theorem hc2601 : searchClosed 43 18 {47,53,71,211,283,383,1531,3061,39667,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,283,383,1531,3061,39667,131071}) [{47,53,71,211,283,383,1531,3061,39667,131071},{47,53,71,211,283,383,1531,3061,39667,131071,524287}] (by decide +kernel) ⟨hc2599,hc2600,True.intro⟩

theorem hc2602 : searchClosed 44 17 {47,53,71,211,283,383,1531,3061,39667,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,283,383,1531,3061,39667,131071}) [{47,53,71,211,283,383,1531,3061,39667,131071}] (by decide +kernel) ⟨hc2601,True.intro⟩

theorem hc2603 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667,79333,131071}=true := by decide +kernel

theorem hc2604 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667,79333,131071,524287}=true := by decide +kernel

theorem hc2605 : searchClosed 43 18 {47,53,71,211,283,383,1531,3061,39667,79333,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,283,383,1531,3061,39667,79333,131071}) [{47,53,71,211,283,383,1531,3061,39667,79333,131071},{47,53,71,211,283,383,1531,3061,39667,79333,131071,524287}] (by decide +kernel) ⟨hc2603,hc2604,True.intro⟩

theorem hc2606 : searchClosed 44 17 {47,53,71,211,283,383,1531,3061,39667,79333,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,283,383,1531,3061,39667,79333,131071}) [{47,53,71,211,283,383,1531,3061,39667,79333,131071}] (by decide +kernel) ⟨hc2605,True.intro⟩

theorem hc2607 : searchClosed 45 16 {47,53,71,211,283,383,1531,3061,39667}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,283,383,1531,3061,39667}) [{47,53,71,211,283,383,1531,3061,39667},{47,53,71,211,283,383,1531,3061,39667,79333},{47,53,71,211,283,383,1531,3061,39667,131071},{47,53,71,211,283,383,1531,3061,39667,79333,131071}] (by decide +kernel) ⟨hc2594,hc2598,hc2602,hc2606,True.intro⟩

theorem hc2608 : searchClosed 46 15 {47,53,71,211,283,383,1531,3061}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,283,383,1531,3061}) [{47,53,71,211,283,383,1531,3061},{47,53,71,211,283,383,1531,3061,39667}] (by decide +kernel) ⟨hc2590,hc2607,True.intro⟩

theorem hc2609 : searchClosed 47 14 {47,53,71,211,283,383,1531,3061}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,283,383,1531,3061}) [{47,53,71,211,283,383,1531,3061}] (by decide +kernel) ⟨hc2608,True.intro⟩

theorem hc2610 : searchClosed 48 13 {47,53,71,211,283,383,1531,3061}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,383,1531,3061}) [{47,53,71,211,283,383,1531,3061}] (by decide +kernel) ⟨hc2609,True.intro⟩

theorem hc2611 : searchClosed 49 12 {47,53,71,211,283,383,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,383,1531,3061}) [{47,53,71,211,283,383,1531,3061}] (by decide +kernel) ⟨hc2610,True.intro⟩

theorem hc2612 : searchClosed 50 11 {47,53,71,211,283,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283,383,1531}) [{47,53,71,211,283,383,1531},{47,53,71,211,283,383,1531,3061}] (by decide +kernel) ⟨hc2587,hc2611,True.intro⟩

theorem hc2613 : searchClosed 51 10 {47,53,71,211,283,383}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,283,383}) [{47,53,71,211,283,383},{47,53,71,211,283,383,1531}] (by decide +kernel) ⟨hc2550,hc2612,True.intro⟩

theorem hc2614 : searchClosed 52 9 {47,53,71,211,283,383}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,283,383}) [{47,53,71,211,283,383}] (by decide +kernel) ⟨hc2613,True.intro⟩

theorem hc2615 : searchClosed 48 13 {47,53,71,211,283,421}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
