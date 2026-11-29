import SeedBudget.SevenTableParts.Part0143

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2472 : searchClosed 41 20 {47,53,71,211,281,283,8191,237163}=true := by decide +kernel

theorem hc2473 : searchClosed 34 27 {47,53,71,211,281,283,8191,237163,1048447}=true := by decide +kernel

theorem hc2474 : searchClosed 35 26 {47,53,71,211,281,283,8191,237163,1048447}=true := close_split (k:=34) (L:=26) (P:={47,53,71,211,281,283,8191,237163,1048447}) [{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2473,True.intro⟩

theorem hc2475 : searchClosed 36 25 {47,53,71,211,281,283,8191,237163,1048447}=true := close_split (k:=35) (L:=25) (P:={47,53,71,211,281,283,8191,237163,1048447}) [{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2474,True.intro⟩

theorem hc2476 : searchClosed 37 24 {47,53,71,211,281,283,8191,237163,1048447}=true := close_split (k:=36) (L:=24) (P:={47,53,71,211,281,283,8191,237163,1048447}) [{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2475,True.intro⟩

theorem hc2477 : searchClosed 38 23 {47,53,71,211,281,283,8191,237163,1048447}=true := close_split (k:=37) (L:=23) (P:={47,53,71,211,281,283,8191,237163,1048447}) [{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2476,True.intro⟩

theorem hc2478 : searchClosed 39 22 {47,53,71,211,281,283,8191,237163,1048447}=true := close_split (k:=38) (L:=22) (P:={47,53,71,211,281,283,8191,237163,1048447}) [{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2477,True.intro⟩

theorem hc2479 : searchClosed 40 21 {47,53,71,211,281,283,8191,237163,1048447}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,281,283,8191,237163,1048447}) [{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2478,True.intro⟩

theorem hc2480 : searchClosed 41 20 {47,53,71,211,281,283,8191,237163,1048447}=true := close_split (k:=40) (L:=20) (P:={47,53,71,211,281,283,8191,237163,1048447}) [{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2479,True.intro⟩

theorem hc2481 : searchClosed 42 19 {47,53,71,211,281,283,8191,237163}=true := close_split (k:=41) (L:=19) (P:={47,53,71,211,281,283,8191,237163}) [{47,53,71,211,281,283,8191,237163},{47,53,71,211,281,283,8191,237163,1048447}] (by decide +kernel) ⟨hc2472,hc2480,True.intro⟩

theorem hc2482 : searchClosed 43 18 {47,53,71,211,281,283,8191,237163}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,281,283,8191,237163}) [{47,53,71,211,281,283,8191,237163}] (by decide +kernel) ⟨hc2481,True.intro⟩

theorem hc2483 : searchClosed 40 21 {47,53,71,211,281,283,8191,262111}=true := by decide +kernel

theorem hc2484 : searchClosed 39 22 {47,53,71,211,281,283,8191,262111,1272367}=true := by decide +kernel

theorem hc2485 : searchClosed 39 22 {47,53,71,211,281,283,8191,262111,1272367,2544733}=true := by decide +kernel

theorem hc2486 : searchClosed 40 21 {47,53,71,211,281,283,8191,262111,1272367}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,281,283,8191,262111,1272367}) [{47,53,71,211,281,283,8191,262111,1272367},{47,53,71,211,281,283,8191,262111,1272367,2544733}] (by decide +kernel) ⟨hc2484,hc2485,True.intro⟩

theorem hc2487 : searchClosed 40 21 {47,53,71,211,281,283,8191,262111,1728511}=true := by decide +kernel

theorem hc2488 : searchClosed 35 26 {47,53,71,211,281,283,8191,262111,1272367,1728511}=true := by decide +kernel

theorem hc2489 : searchClosed 35 26 {47,53,71,211,281,283,8191,262111,1272367,1728511,55312351}=true := by decide +kernel

theorem hc2490 : searchClosed 36 25 {47,53,71,211,281,283,8191,262111,1272367,1728511}=true := close_split (k:=35) (L:=25) (P:={47,53,71,211,281,283,8191,262111,1272367,1728511}) [{47,53,71,211,281,283,8191,262111,1272367,1728511},{47,53,71,211,281,283,8191,262111,1272367,1728511,55312351}] (by decide +kernel) ⟨hc2488,hc2489,True.intro⟩

theorem hc2491 : searchClosed 37 24 {47,53,71,211,281,283,8191,262111,1272367,1728511}=true := close_split (k:=36) (L:=24) (P:={47,53,71,211,281,283,8191,262111,1272367,1728511}) [{47,53,71,211,281,283,8191,262111,1272367,1728511}] (by decide +kernel) ⟨hc2490,True.intro⟩

theorem hc2492 : searchClosed 38 23 {47,53,71,211,281,283,8191,262111,1272367,1728511}=true := close_split (k:=37) (L:=23) (P:={47,53,71,211,281,283,8191,262111,1272367,1728511}) [{47,53,71,211,281,283,8191,262111,1272367,1728511}] (by decide +kernel) ⟨hc2491,True.intro⟩

theorem hc2493 : searchClosed 39 22 {47,53,71,211,281,283,8191,262111,1272367,1728511}=true := close_split (k:=38) (L:=22) (P:={47,53,71,211,281,283,8191,262111,1272367,1728511}) [{47,53,71,211,281,283,8191,262111,1272367,1728511}] (by decide +kernel) ⟨hc2492,True.intro⟩

theorem hc2494 : searchClosed 40 21 {47,53,71,211,281,283,8191,262111,1272367,1728511}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,281,283,8191,262111,1272367,1728511}) [{47,53,71,211,281,283,8191,262111,1272367,1728511}] (by decide +kernel) ⟨hc2493,True.intro⟩

theorem hc2495 : searchClosed 41 20 {47,53,71,211,281,283,8191,262111}=true := close_split (k:=40) (L:=20) (P:={47,53,71,211,281,283,8191,262111}) [{47,53,71,211,281,283,8191,262111},{47,53,71,211,281,283,8191,262111,1272367},{47,53,71,211,281,283,8191,262111,1728511},{47,53,71,211,281,283,8191,262111,1272367,1728511}] (by decide +kernel) ⟨hc2483,hc2486,hc2487,hc2494,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
