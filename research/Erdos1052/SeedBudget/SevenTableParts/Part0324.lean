import SeedBudget.SevenTableParts.Part0323

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3396 : searchClosed 49 12 {47,53,127,383,563,1523,1531,2251,3391}=true := by decide +kernel

theorem hc3397 : searchClosed 49 12 {47,53,127,383,563,1523,1531,3061,3391}=true := by decide +kernel

theorem hc3398 : searchClosed 49 12 {47,53,127,383,563,1523,1531,2251,3061,3391}=true := by decide +kernel

theorem hc3399 : searchClosed 50 11 {47,53,127,383,563,1523,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,383,563,1523,1531}) [{47,53,127,383,563,1523,1531},{47,53,127,383,563,1523,1531,2251},{47,53,127,383,563,1523,1531,3061},{47,53,127,383,563,1523,1531,3391},{47,53,127,383,563,1523,1531,2251,3061},{47,53,127,383,563,1523,1531,2251,3391},{47,53,127,383,563,1523,1531,3061,3391},{47,53,127,383,563,1523,1531,2251,3061,3391}] (by decide +kernel) ⟨hc3391,hc3392,hc3393,hc3394,hc3395,hc3396,hc3397,hc3398,True.intro⟩

theorem hc3400 : searchClosed 51 10 {47,53,127,383,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,383,563}) [{47,53,127,383,563},{47,53,127,383,563,1523},{47,53,127,383,563,1531},{47,53,127,383,563,1523,1531}] (by decide +kernel) ⟨hc3376,hc3377,hc3390,hc3399,True.intro⟩

theorem hc3401 : searchClosed 50 11 {47,53,127,383,751}=true := by decide +kernel

theorem hc3402 : searchClosed 50 11 {47,53,127,383,751,1151}=true := by decide +kernel

theorem hc3403 : searchClosed 50 11 {47,53,127,383,751,1523}=true := by decide +kernel

theorem hc3404 : searchClosed 50 11 {47,53,127,383,751,1531}=true := by decide +kernel

theorem hc3405 : searchClosed 50 11 {47,53,127,383,751,1907}=true := by decide +kernel

theorem hc3406 : searchClosed 50 11 {47,53,127,383,751,1151,1531}=true := by decide +kernel

theorem hc3407 : searchClosed 50 11 {47,53,127,383,751,1523,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
