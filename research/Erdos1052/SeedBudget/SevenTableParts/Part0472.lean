import SeedBudget.SevenTableParts.Part0471

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5388 : searchClosed 47 14 {47,53,127,191,211,281,383,1531,3061,6121}=true := by decide +kernel

theorem hc5389 : searchClosed 47 14 {47,53,127,191,211,281,383,1531,3061,6121,12241}=true := by decide +kernel

theorem hc5390 : searchClosed 48 13 {47,53,127,191,211,281,383,1531,3061,6121}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,383,1531,3061,6121}) [{47,53,127,191,211,281,383,1531,3061,6121},{47,53,127,191,211,281,383,1531,3061,6121,12241}] (by decide +kernel) ⟨hc5388,hc5389,True.intro⟩

theorem hc5391 : searchClosed 47 14 {47,53,127,191,211,281,383,1531,3061,8191}=true := by decide +kernel

theorem hc5392 : searchClosed 47 14 {47,53,127,191,211,281,383,1531,3061,8191,16381}=true := by decide +kernel

theorem hc5393 : searchClosed 48 13 {47,53,127,191,211,281,383,1531,3061,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,383,1531,3061,8191}) [{47,53,127,191,211,281,383,1531,3061,8191},{47,53,127,191,211,281,383,1531,3061,8191,16381}] (by decide +kernel) ⟨hc5391,hc5392,True.intro⟩

theorem hc5394 : searchClosed 47 14 {47,53,127,191,211,281,383,1531,3061,6121,8191}=true := by decide +kernel

theorem hc5395 : searchClosed 47 14 {47,53,127,191,211,281,383,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc5396 : searchClosed 47 14 {47,53,127,191,211,281,383,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc5397 : searchClosed 46 15 {47,53,127,191,211,281,383,1531,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc5398 : searchClosed 45 16 {47,53,127,191,211,281,383,1531,3061,6121,8191,12241,16381,24481}=true := by decide +kernel

theorem hc5399 : searchClosed 45 16 {47,53,127,191,211,281,383,1531,3061,6121,8191,12241,16381,24481,53593}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
