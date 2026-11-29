import SeedBudget.SevenTableParts.Part0478

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5448 : searchClosed 47 14 {47,53,127,191,211,281,383,1123,1531,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,281,383,1123,1531,8191,16381}) [{47,53,127,191,211,281,383,1123,1531,8191,16381}] (by decide +kernel) ⟨hc5447,True.intro⟩

theorem hc5449 : searchClosed 48 13 {47,53,127,191,211,281,383,1123,1531,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,383,1123,1531,8191}) [{47,53,127,191,211,281,383,1123,1531,8191},{47,53,127,191,211,281,383,1123,1531,8191,16381}] (by decide +kernel) ⟨hc5432,hc5448,True.intro⟩

theorem hc5450 : searchClosed 49 12 {47,53,127,191,211,281,383,1123,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,383,1123,1531}) [{47,53,127,191,211,281,383,1123,1531},{47,53,127,191,211,281,383,1123,1531,8191}] (by decide +kernel) ⟨hc5411,hc5449,True.intro⟩

theorem hc5451 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,3061}=true := by decide +kernel

theorem hc5452 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,3061,143743}=true := by decide +kernel

theorem hc5453 : searchClosed 44 17 {47,53,127,191,211,281,383,1123,1531,3061}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,281,383,1123,1531,3061}) [{47,53,127,191,211,281,383,1123,1531,3061},{47,53,127,191,211,281,383,1123,1531,3061,143743}] (by decide +kernel) ⟨hc5451,hc5452,True.intro⟩

theorem hc5454 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,3061,131071}=true := by decide +kernel

theorem hc5455 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,3061,131071,143743}=true := by decide +kernel

theorem hc5456 : searchClosed 44 17 {47,53,127,191,211,281,383,1123,1531,3061,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,281,383,1123,1531,3061,131071}) [{47,53,127,191,211,281,383,1123,1531,3061,131071},{47,53,127,191,211,281,383,1123,1531,3061,131071,143743}] (by decide +kernel) ⟨hc5454,hc5455,True.intro⟩

theorem hc5457 : searchClosed 45 16 {47,53,127,191,211,281,383,1123,1531,3061}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,281,383,1123,1531,3061}) [{47,53,127,191,211,281,383,1123,1531,3061},{47,53,127,191,211,281,383,1123,1531,3061,131071}] (by decide +kernel) ⟨hc5453,hc5456,True.intro⟩

theorem hc5458 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,3061,53593}=true := by decide +kernel

theorem hc5459 : searchClosed 43 18 {47,53,127,191,211,281,383,1123,1531,3061,53593,143743}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
