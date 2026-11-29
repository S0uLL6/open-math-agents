import SeedBudget.SevenTableParts.Part0470

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5376 : searchClosed 49 12 {47,53,127,191,211,281,383}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,383}) [{47,53,127,191,211,281,383},{47,53,127,191,211,281,383,8191}] (by decide +kernel) ⟨hc5374,hc5375,True.intro⟩

theorem hc5377 : searchClosed 50 11 {47,53,127,191,211,281,383}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,383}) [{47,53,127,191,211,281,383}] (by decide +kernel) ⟨hc5376,True.intro⟩

theorem hc5378 : searchClosed 48 13 {47,53,127,191,211,281,383,1123}=true := by decide +kernel

theorem hc5379 : searchClosed 47 14 {47,53,127,191,211,281,383,1123,8191}=true := by decide +kernel

theorem hc5380 : searchClosed 47 14 {47,53,127,191,211,281,383,1123,8191,16381}=true := by decide +kernel

theorem hc5381 : searchClosed 48 13 {47,53,127,191,211,281,383,1123,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,383,1123,8191}) [{47,53,127,191,211,281,383,1123,8191},{47,53,127,191,211,281,383,1123,8191,16381}] (by decide +kernel) ⟨hc5379,hc5380,True.intro⟩

theorem hc5382 : searchClosed 49 12 {47,53,127,191,211,281,383,1123}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,383,1123}) [{47,53,127,191,211,281,383,1123},{47,53,127,191,211,281,383,1123,8191}] (by decide +kernel) ⟨hc5378,hc5381,True.intro⟩

theorem hc5383 : searchClosed 50 11 {47,53,127,191,211,281,383,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,383,1123}) [{47,53,127,191,211,281,383,1123}] (by decide +kernel) ⟨hc5382,True.intro⟩

theorem hc5384 : searchClosed 48 13 {47,53,127,191,211,281,383,1531}=true := by decide +kernel

theorem hc5385 : searchClosed 48 13 {47,53,127,191,211,281,383,1531,8191}=true := by decide +kernel

theorem hc5386 : searchClosed 49 12 {47,53,127,191,211,281,383,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,383,1531}) [{47,53,127,191,211,281,383,1531},{47,53,127,191,211,281,383,1531,8191}] (by decide +kernel) ⟨hc5384,hc5385,True.intro⟩

theorem hc5387 : searchClosed 48 13 {47,53,127,191,211,281,383,1531,3061}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
