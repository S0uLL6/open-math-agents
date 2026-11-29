import SeedBudget.SevenTableParts.Part0402

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4548 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4549 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,6143,8191}=true := by decide +kernel

theorem hc4550 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,5051,6121,8191}=true := by decide +kernel

theorem hc4551 : searchClosed 48 13 {47,53,127,211,383,421,761,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc4552 : searchClosed 49 12 {47,53,127,211,383,421,761,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,761,1531,3061}) [{47,53,127,211,383,421,761,1531,3061},{47,53,127,211,383,421,761,1531,3061,5051},{47,53,127,211,383,421,761,1531,3061,6121},{47,53,127,211,383,421,761,1531,3061,6143},{47,53,127,211,383,421,761,1531,3061,8191},{47,53,127,211,383,421,761,1531,3061,5051,6121},{47,53,127,211,383,421,761,1531,3061,5051,8191},{47,53,127,211,383,421,761,1531,3061,6121,6143},{47,53,127,211,383,421,761,1531,3061,6121,8191},{47,53,127,211,383,421,761,1531,3061,6143,8191},{47,53,127,211,383,421,761,1531,3061,5051,6121,8191},{47,53,127,211,383,421,761,1531,3061,6121,6143,8191}] (by decide +kernel) ⟨hc4540,hc4541,hc4542,hc4543,hc4544,hc4545,hc4546,hc4547,hc4548,hc4549,hc4550,hc4551,True.intro⟩

theorem hc4553 : searchClosed 50 11 {47,53,127,211,383,421,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,761,1531}) [{47,53,127,211,383,421,761,1531},{47,53,127,211,383,421,761,1531,3061}] (by decide +kernel) ⟨hc4539,hc4552,True.intro⟩

theorem hc4554 : searchClosed 51 10 {47,53,127,211,383,421,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383,421,761}) [{47,53,127,211,383,421,761},{47,53,127,211,383,421,761,1531}] (by decide +kernel) ⟨hc4538,hc4553,True.intro⟩

theorem hc4555 : searchClosed 50 11 {47,53,127,211,383,421,563,761}=true := by decide +kernel

theorem hc4556 : searchClosed 49 12 {47,53,127,211,383,421,563,761,1531}=true := by decide +kernel

theorem hc4557 : searchClosed 49 12 {47,53,127,211,383,421,563,761,1531,2251}=true := by decide +kernel

theorem hc4558 : searchClosed 49 12 {47,53,127,211,383,421,563,761,1531,3061}=true := by decide +kernel

theorem hc4559 : searchClosed 48 13 {47,53,127,211,383,421,563,761,1531,2251,3061}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
