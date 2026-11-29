import SeedBudget.SevenTableParts.Part0322

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3384 : searchClosed 49 12 {47,53,127,383,563,1531,2251,3061}=true := by decide +kernel

theorem hc3385 : searchClosed 49 12 {47,53,127,383,563,1531,2251,3391}=true := by decide +kernel

theorem hc3386 : searchClosed 49 12 {47,53,127,383,563,1531,2543,3061}=true := by decide +kernel

theorem hc3387 : searchClosed 49 12 {47,53,127,383,563,1531,3061,3391}=true := by decide +kernel

theorem hc3388 : searchClosed 49 12 {47,53,127,383,563,1531,2251,2543,3061}=true := by decide +kernel

theorem hc3389 : searchClosed 49 12 {47,53,127,383,563,1531,2251,3061,3391}=true := by decide +kernel

theorem hc3390 : searchClosed 50 11 {47,53,127,383,563,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,383,563,1531}) [{47,53,127,383,563,1531},{47,53,127,383,563,1531,2251},{47,53,127,383,563,1531,2543},{47,53,127,383,563,1531,3061},{47,53,127,383,563,1531,3391},{47,53,127,383,563,1531,2251,2543},{47,53,127,383,563,1531,2251,3061},{47,53,127,383,563,1531,2251,3391},{47,53,127,383,563,1531,2543,3061},{47,53,127,383,563,1531,3061,3391},{47,53,127,383,563,1531,2251,2543,3061},{47,53,127,383,563,1531,2251,3061,3391}] (by decide +kernel) ⟨hc3378,hc3379,hc3380,hc3381,hc3382,hc3383,hc3384,hc3385,hc3386,hc3387,hc3388,hc3389,True.intro⟩

theorem hc3391 : searchClosed 49 12 {47,53,127,383,563,1523,1531}=true := by decide +kernel

theorem hc3392 : searchClosed 49 12 {47,53,127,383,563,1523,1531,2251}=true := by decide +kernel

theorem hc3393 : searchClosed 49 12 {47,53,127,383,563,1523,1531,3061}=true := by decide +kernel

theorem hc3394 : searchClosed 49 12 {47,53,127,383,563,1523,1531,3391}=true := by decide +kernel

theorem hc3395 : searchClosed 49 12 {47,53,127,383,563,1523,1531,2251,3061}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
