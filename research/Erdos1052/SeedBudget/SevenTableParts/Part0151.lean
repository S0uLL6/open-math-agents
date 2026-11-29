import SeedBudget.SevenTableParts.Part0150

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2580 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667,48991,79333}=true := by decide +kernel

theorem hc2581 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667,48991,131071}=true := by decide +kernel

theorem hc2582 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667,48991,79333,131071}=true := by decide +kernel

theorem hc2583 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191,16381,39667,48991}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,283,383,1531,8191,16381,39667,48991}) [{47,53,71,211,283,383,1531,8191,16381,39667,48991},{47,53,71,211,283,383,1531,8191,16381,39667,48991,79333},{47,53,71,211,283,383,1531,8191,16381,39667,48991,131071},{47,53,71,211,283,383,1531,8191,16381,39667,48991,79333,131071}] (by decide +kernel) ⟨hc2579,hc2580,hc2581,hc2582,True.intro⟩

theorem hc2584 : searchClosed 46 15 {47,53,71,211,283,383,1531,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,283,383,1531,8191,16381}) [{47,53,71,211,283,383,1531,8191,16381},{47,53,71,211,283,383,1531,8191,16381,39667},{47,53,71,211,283,383,1531,8191,16381,48991},{47,53,71,211,283,383,1531,8191,16381,39667,48991}] (by decide +kernel) ⟨hc2572,hc2577,hc2578,hc2583,True.intro⟩

theorem hc2585 : searchClosed 47 14 {47,53,71,211,283,383,1531,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,283,383,1531,8191,16381}) [{47,53,71,211,283,383,1531,8191,16381}] (by decide +kernel) ⟨hc2584,True.intro⟩

theorem hc2586 : searchClosed 48 13 {47,53,71,211,283,383,1531,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,383,1531,8191}) [{47,53,71,211,283,383,1531,8191},{47,53,71,211,283,383,1531,8191,16381}] (by decide +kernel) ⟨hc2571,hc2585,True.intro⟩

theorem hc2587 : searchClosed 49 12 {47,53,71,211,283,383,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,383,1531}) [{47,53,71,211,283,383,1531},{47,53,71,211,283,383,1531,8191}] (by decide +kernel) ⟨hc2557,hc2586,True.intro⟩

theorem hc2588 : searchClosed 44 17 {47,53,71,211,283,383,1531,3061}=true := by decide +kernel

theorem hc2589 : searchClosed 44 17 {47,53,71,211,283,383,1531,3061,131071}=true := by decide +kernel

theorem hc2590 : searchClosed 45 16 {47,53,71,211,283,383,1531,3061}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,283,383,1531,3061}) [{47,53,71,211,283,383,1531,3061},{47,53,71,211,283,383,1531,3061,131071}] (by decide +kernel) ⟨hc2588,hc2589,True.intro⟩

theorem hc2591 : searchClosed 42 19 {47,53,71,211,283,383,1531,3061,39667}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
