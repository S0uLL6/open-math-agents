import SeedBudget.SevenTableParts.Part0321

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3360 : searchClosed 50 11 {47,53,127,383,1531}=true := by decide +kernel

theorem hc3361 : searchClosed 50 11 {47,53,127,383,1907}=true := by decide +kernel

theorem hc3362 : searchClosed 50 11 {47,53,127,383,1151,1531}=true := by decide +kernel

theorem hc3363 : searchClosed 50 11 {47,53,127,383,1523,1531}=true := by decide +kernel

theorem hc3364 : searchClosed 50 11 {47,53,127,383,1531,1907}=true := by decide +kernel

theorem hc3365 : searchClosed 51 10 {47,53,127,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,383}) [{47,53,127,383},{47,53,127,383,1151},{47,53,127,383,1523},{47,53,127,383,1531},{47,53,127,383,1907},{47,53,127,383,1151,1531},{47,53,127,383,1523,1531},{47,53,127,383,1531,1907}] (by decide +kernel) ⟨hc3357,hc3358,hc3359,hc3360,hc3361,hc3362,hc3363,hc3364,True.intro⟩

theorem hc3366 : searchClosed 49 12 {47,53,127,383,563}=true := by decide +kernel

theorem hc3367 : searchClosed 49 12 {47,53,127,383,563,2251}=true := by decide +kernel

theorem hc3368 : searchClosed 49 12 {47,53,127,383,563,2297}=true := by decide +kernel

theorem hc3369 : searchClosed 49 12 {47,53,127,383,563,2543}=true := by decide +kernel

theorem hc3370 : searchClosed 49 12 {47,53,127,383,563,3391}=true := by decide +kernel

theorem hc3371 : searchClosed 49 12 {47,53,127,383,563,2251,2297}=true := by decide +kernel

theorem hc3372 : searchClosed 49 12 {47,53,127,383,563,2251,2543}=true := by decide +kernel

theorem hc3373 : searchClosed 49 12 {47,53,127,383,563,2251,3391}=true := by decide +kernel

theorem hc3374 : searchClosed 49 12 {47,53,127,383,563,2297,3391}=true := by decide +kernel

theorem hc3375 : searchClosed 49 12 {47,53,127,383,563,2251,2297,3391}=true := by decide +kernel

theorem hc3376 : searchClosed 50 11 {47,53,127,383,563}=true := close_split (k:=49) (L:=11) (P:={47,53,127,383,563}) [{47,53,127,383,563},{47,53,127,383,563,2251},{47,53,127,383,563,2297},{47,53,127,383,563,2543},{47,53,127,383,563,3391},{47,53,127,383,563,2251,2297},{47,53,127,383,563,2251,2543},{47,53,127,383,563,2251,3391},{47,53,127,383,563,2297,3391},{47,53,127,383,563,2251,2297,3391}] (by decide +kernel) ⟨hc3366,hc3367,hc3368,hc3369,hc3370,hc3371,hc3372,hc3373,hc3374,hc3375,True.intro⟩

theorem hc3377 : searchClosed 50 11 {47,53,127,383,563,1523}=true := by decide +kernel

theorem hc3378 : searchClosed 49 12 {47,53,127,383,563,1531}=true := by decide +kernel

theorem hc3379 : searchClosed 49 12 {47,53,127,383,563,1531,2251}=true := by decide +kernel

theorem hc3380 : searchClosed 49 12 {47,53,127,383,563,1531,2543}=true := by decide +kernel

theorem hc3381 : searchClosed 49 12 {47,53,127,383,563,1531,3061}=true := by decide +kernel

theorem hc3382 : searchClosed 49 12 {47,53,127,383,563,1531,3391}=true := by decide +kernel

theorem hc3383 : searchClosed 49 12 {47,53,127,383,563,1531,2251,2543}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
