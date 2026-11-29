import SeedBudget.SevenTableParts.Part0149

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2568 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667,48991,79333,131071}=true := by decide +kernel

theorem hc2569 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191,39667,48991}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,283,383,1531,8191,39667,48991}) [{47,53,71,211,283,383,1531,8191,39667,48991},{47,53,71,211,283,383,1531,8191,39667,48991,79333},{47,53,71,211,283,383,1531,8191,39667,48991,131071},{47,53,71,211,283,383,1531,8191,39667,48991,79333,131071}] (by decide +kernel) ⟨hc2565,hc2566,hc2567,hc2568,True.intro⟩

theorem hc2570 : searchClosed 46 15 {47,53,71,211,283,383,1531,8191}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,283,383,1531,8191}) [{47,53,71,211,283,383,1531,8191},{47,53,71,211,283,383,1531,8191,39667},{47,53,71,211,283,383,1531,8191,48991},{47,53,71,211,283,383,1531,8191,39667,48991}] (by decide +kernel) ⟨hc2558,hc2563,hc2564,hc2569,True.intro⟩

theorem hc2571 : searchClosed 47 14 {47,53,71,211,283,383,1531,8191}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,283,383,1531,8191}) [{47,53,71,211,283,383,1531,8191}] (by decide +kernel) ⟨hc2570,True.intro⟩

theorem hc2572 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191,16381}=true := by decide +kernel

theorem hc2573 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667}=true := by decide +kernel

theorem hc2574 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667,79333}=true := by decide +kernel

theorem hc2575 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667,131071}=true := by decide +kernel

theorem hc2576 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667,79333,131071}=true := by decide +kernel

theorem hc2577 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191,16381,39667}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,283,383,1531,8191,16381,39667}) [{47,53,71,211,283,383,1531,8191,16381,39667},{47,53,71,211,283,383,1531,8191,16381,39667,79333},{47,53,71,211,283,383,1531,8191,16381,39667,131071},{47,53,71,211,283,383,1531,8191,16381,39667,79333,131071}] (by decide +kernel) ⟨hc2573,hc2574,hc2575,hc2576,True.intro⟩

theorem hc2578 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191,16381,48991}=true := by decide +kernel

theorem hc2579 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,16381,39667,48991}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
