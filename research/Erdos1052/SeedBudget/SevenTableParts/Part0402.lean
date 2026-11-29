import SeedBudget.SevenTableParts.Part0401

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4536 : searchClosed 49 12 {47,53,127,211,383,421,761}=true := by decide +kernel

theorem hc4537 : searchClosed 49 12 {47,53,127,211,383,421,761,2297}=true := by decide +kernel

theorem hc4538 : searchClosed 50 11 {47,53,127,211,383,421,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,761}) [{47,53,127,211,383,421,761},{47,53,127,211,383,421,761,2297}] (by decide +kernel) ⟨hc4536,hc4537,True.intro⟩

theorem hc4539 : searchClosed 49 12 {47,53,127,211,383,421,761,1531}=true := by decide +kernel

theorem hc4540 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061}=true := by decide +kernel

theorem hc4541 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,5051}=true := by decide +kernel

theorem hc4542 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,6121}=true := by decide +kernel

theorem hc4543 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,6143}=true := by decide +kernel

theorem hc4544 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,8191}=true := by decide +kernel

theorem hc4545 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,5051,6121}=true := by decide +kernel

theorem hc4546 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,5051,8191}=true := by decide +kernel

theorem hc4547 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,6121,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
