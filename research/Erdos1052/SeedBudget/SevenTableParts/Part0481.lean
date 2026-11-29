import SeedBudget.SevenTableParts.Part0480

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5472 : searchClosed 47 14 {47,53,127,191,211,281,383,1123,1531,3061}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,281,383,1123,1531,3061}) [{47,53,127,191,211,281,383,1123,1531,3061}] (by decide +kernel) ⟨hc5471,True.intro⟩

theorem hc5473 : searchClosed 48 13 {47,53,127,191,211,281,383,1123,1531,3061}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,383,1123,1531,3061}) [{47,53,127,191,211,281,383,1123,1531,3061}] (by decide +kernel) ⟨hc5472,True.intro⟩

theorem hc5474 : searchClosed 49 12 {47,53,127,191,211,281,383,1123,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,383,1123,1531,3061}) [{47,53,127,191,211,281,383,1123,1531,3061}] (by decide +kernel) ⟨hc5473,True.intro⟩

theorem hc5475 : searchClosed 50 11 {47,53,127,191,211,281,383,1123,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,383,1123,1531}) [{47,53,127,191,211,281,383,1123,1531},{47,53,127,191,211,281,383,1123,1531,3061}] (by decide +kernel) ⟨hc5450,hc5474,True.intro⟩

theorem hc5476 : searchClosed 51 10 {47,53,127,191,211,281,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,281,383}) [{47,53,127,191,211,281,383},{47,53,127,191,211,281,383,1123},{47,53,127,191,211,281,383,1531},{47,53,127,191,211,281,383,1123,1531}] (by decide +kernel) ⟨hc5377,hc5383,hc5404,hc5475,True.intro⟩

theorem hc5477 : searchClosed 52 9 {47,53,127,191,211,281,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,211,281,383}) [{47,53,127,191,211,281,383}] (by decide +kernel) ⟨hc5476,True.intro⟩

theorem hc5478 : searchClosed 48 13 {47,53,127,191,211,281,421}=true := by decide +kernel

theorem hc5479 : searchClosed 48 13 {47,53,127,191,211,281,421,4583}=true := by decide +kernel

theorem hc5480 : searchClosed 48 13 {47,53,127,191,211,281,421,5051}=true := by decide +kernel

theorem hc5481 : searchClosed 48 13 {47,53,127,191,211,281,421,6143}=true := by decide +kernel

theorem hc5482 : searchClosed 47 14 {47,53,127,191,211,281,421,8191}=true := by decide +kernel

theorem hc5483 : searchClosed 47 14 {47,53,127,191,211,281,421,8191,10103}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
