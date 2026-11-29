import SeedBudget.SevenTableParts.Part0147

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2544 : searchClosed 52 9 {47,53,71,211,281,421}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,281,421}) [{47,53,71,211,281,421}] (by decide +kernel) ⟨hc2543,True.intro⟩

theorem hc2545 : searchClosed 48 13 {47,53,71,211,283,383}=true := by decide +kernel

theorem hc2546 : searchClosed 47 14 {47,53,71,211,283,383,8191}=true := by decide +kernel

theorem hc2547 : searchClosed 47 14 {47,53,71,211,283,383,8191,16381}=true := by decide +kernel

theorem hc2548 : searchClosed 48 13 {47,53,71,211,283,383,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,383,8191}) [{47,53,71,211,283,383,8191},{47,53,71,211,283,383,8191,16381}] (by decide +kernel) ⟨hc2546,hc2547,True.intro⟩

theorem hc2549 : searchClosed 49 12 {47,53,71,211,283,383}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,383}) [{47,53,71,211,283,383},{47,53,71,211,283,383,8191}] (by decide +kernel) ⟨hc2545,hc2548,True.intro⟩

theorem hc2550 : searchClosed 50 11 {47,53,71,211,283,383}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283,383}) [{47,53,71,211,283,383}] (by decide +kernel) ⟨hc2549,True.intro⟩

theorem hc2551 : searchClosed 45 16 {47,53,71,211,283,383,1531}=true := by decide +kernel

theorem hc2552 : searchClosed 45 16 {47,53,71,211,283,383,1531,39667}=true := by decide +kernel

theorem hc2553 : searchClosed 45 16 {47,53,71,211,283,383,1531,48991}=true := by decide +kernel

theorem hc2554 : searchClosed 45 16 {47,53,71,211,283,383,1531,39667,48991}=true := by decide +kernel

theorem hc2555 : searchClosed 46 15 {47,53,71,211,283,383,1531}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,283,383,1531}) [{47,53,71,211,283,383,1531},{47,53,71,211,283,383,1531,39667},{47,53,71,211,283,383,1531,48991},{47,53,71,211,283,383,1531,39667,48991}] (by decide +kernel) ⟨hc2551,hc2552,hc2553,hc2554,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
