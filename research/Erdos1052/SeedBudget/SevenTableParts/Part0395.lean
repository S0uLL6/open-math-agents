import SeedBudget.SevenTableParts.Part0394

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4440 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,4603,6007,8191}=true := by decide +kernel

theorem hc4441 : searchClosed 49 12 {47,53,127,211,383,421,751,1151,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,751,1151,1531}) [{47,53,127,211,383,421,751,1151,1531},{47,53,127,211,383,421,751,1151,1531,4603},{47,53,127,211,383,421,751,1151,1531,6007},{47,53,127,211,383,421,751,1151,1531,8191},{47,53,127,211,383,421,751,1151,1531,4603,6007},{47,53,127,211,383,421,751,1151,1531,4603,8191},{47,53,127,211,383,421,751,1151,1531,6007,8191},{47,53,127,211,383,421,751,1151,1531,4603,6007,8191}] (by decide +kernel) ⟨hc4433,hc4434,hc4435,hc4436,hc4437,hc4438,hc4439,hc4440,True.intro⟩

theorem hc4442 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061}=true := by decide +kernel

theorem hc4443 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,4603}=true := by decide +kernel

theorem hc4444 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,6007}=true := by decide +kernel

theorem hc4445 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,6121}=true := by decide +kernel

theorem hc4446 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,8191}=true := by decide +kernel

theorem hc4447 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,4603,6007}=true := by decide +kernel

theorem hc4448 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,4603,6121}=true := by decide +kernel

theorem hc4449 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,4603,8191}=true := by decide +kernel

theorem hc4450 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,6007,6121}=true := by decide +kernel

theorem hc4451 : searchClosed 48 13 {47,53,127,211,383,421,751,1151,1531,3061,6007,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
