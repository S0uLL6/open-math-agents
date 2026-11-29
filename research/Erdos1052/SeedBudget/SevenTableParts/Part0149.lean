import SeedBudget.SevenTableParts.Part0148

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2556 : searchClosed 47 14 {47,53,71,211,283,383,1531}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,283,383,1531}) [{47,53,71,211,283,383,1531}] (by decide +kernel) ⟨hc2555,True.intro⟩

theorem hc2557 : searchClosed 48 13 {47,53,71,211,283,383,1531}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,383,1531}) [{47,53,71,211,283,383,1531}] (by decide +kernel) ⟨hc2556,True.intro⟩

theorem hc2558 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191}=true := by decide +kernel

theorem hc2559 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667}=true := by decide +kernel

theorem hc2560 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667,79333}=true := by decide +kernel

theorem hc2561 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667,131071}=true := by decide +kernel

theorem hc2562 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667,79333,131071}=true := by decide +kernel

theorem hc2563 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191,39667}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,283,383,1531,8191,39667}) [{47,53,71,211,283,383,1531,8191,39667},{47,53,71,211,283,383,1531,8191,39667,79333},{47,53,71,211,283,383,1531,8191,39667,131071},{47,53,71,211,283,383,1531,8191,39667,79333,131071}] (by decide +kernel) ⟨hc2559,hc2560,hc2561,hc2562,True.intro⟩

theorem hc2564 : searchClosed 45 16 {47,53,71,211,283,383,1531,8191,48991}=true := by decide +kernel

theorem hc2565 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667,48991}=true := by decide +kernel

theorem hc2566 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667,48991,79333}=true := by decide +kernel

theorem hc2567 : searchClosed 44 17 {47,53,71,211,283,383,1531,8191,39667,48991,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
