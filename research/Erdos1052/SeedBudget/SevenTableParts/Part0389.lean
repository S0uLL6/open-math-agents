import SeedBudget.SevenTableParts.Part0388

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4368 : searchClosed 49 12 {47,53,127,211,383,421,751,1523,2297}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,751,1523,2297}) [{47,53,127,211,383,421,751,1523,2297},{47,53,127,211,383,421,751,1523,2297,6007},{47,53,127,211,383,421,751,1523,2297,6091},{47,53,127,211,383,421,751,1523,2297,8191},{47,53,127,211,383,421,751,1523,2297,6007,6091},{47,53,127,211,383,421,751,1523,2297,6007,8191},{47,53,127,211,383,421,751,1523,2297,6091,8191},{47,53,127,211,383,421,751,1523,2297,6007,6091,8191}] (by decide +kernel) ⟨hc4360,hc4361,hc4362,hc4363,hc4364,hc4365,hc4366,hc4367,True.intro⟩

theorem hc4369 : searchClosed 50 11 {47,53,127,211,383,421,751,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,751,1523}) [{47,53,127,211,383,421,751,1523},{47,53,127,211,383,421,751,1523,2297}] (by decide +kernel) ⟨hc4359,hc4368,True.intro⟩

theorem hc4370 : searchClosed 48 13 {47,53,127,211,383,421,751,1531}=true := by decide +kernel

theorem hc4371 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,5051}=true := by decide +kernel

theorem hc4372 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,6007}=true := by decide +kernel

theorem hc4373 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,6143}=true := by decide +kernel

theorem hc4374 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,7577}=true := by decide +kernel

theorem hc4375 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,8191}=true := by decide +kernel

theorem hc4376 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,5051,6007}=true := by decide +kernel

theorem hc4377 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,5051,6143}=true := by decide +kernel

theorem hc4378 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,5051,8191}=true := by decide +kernel

theorem hc4379 : searchClosed 48 13 {47,53,127,211,383,421,751,1531,6007,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
