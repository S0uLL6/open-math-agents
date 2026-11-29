import SeedBudget.SevenTableParts.Part0403

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4560 : searchClosed 48 13 {47,53,127,211,383,421,563,761,1531,2251,3061,6121}=true := by decide +kernel

theorem hc4561 : searchClosed 48 13 {47,53,127,211,383,421,563,761,1531,2251,3061,8191}=true := by decide +kernel

theorem hc4562 : searchClosed 48 13 {47,53,127,211,383,421,563,761,1531,2251,3061,6121,8191}=true := by decide +kernel

theorem hc4563 : searchClosed 49 12 {47,53,127,211,383,421,563,761,1531,2251,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,563,761,1531,2251,3061}) [{47,53,127,211,383,421,563,761,1531,2251,3061},{47,53,127,211,383,421,563,761,1531,2251,3061,6121},{47,53,127,211,383,421,563,761,1531,2251,3061,8191},{47,53,127,211,383,421,563,761,1531,2251,3061,6121,8191}] (by decide +kernel) ⟨hc4559,hc4560,hc4561,hc4562,True.intro⟩

theorem hc4564 : searchClosed 50 11 {47,53,127,211,383,421,563,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,563,761,1531}) [{47,53,127,211,383,421,563,761,1531},{47,53,127,211,383,421,563,761,1531,2251},{47,53,127,211,383,421,563,761,1531,3061},{47,53,127,211,383,421,563,761,1531,2251,3061}] (by decide +kernel) ⟨hc4556,hc4557,hc4558,hc4563,True.intro⟩

theorem hc4565 : searchClosed 51 10 {47,53,127,211,383,421,563,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383,421,563,761}) [{47,53,127,211,383,421,563,761},{47,53,127,211,383,421,563,761,1531}] (by decide +kernel) ⟨hc4555,hc4564,True.intro⟩

theorem hc4566 : searchClosed 48 13 {47,53,127,211,383,421,751,761}=true := by decide +kernel

theorem hc4567 : searchClosed 48 13 {47,53,127,211,383,421,751,761,5051}=true := by decide +kernel

theorem hc4568 : searchClosed 48 13 {47,53,127,211,383,421,751,761,6007}=true := by decide +kernel

theorem hc4569 : searchClosed 48 13 {47,53,127,211,383,421,751,761,6143}=true := by decide +kernel

theorem hc4570 : searchClosed 48 13 {47,53,127,211,383,421,751,761,8191}=true := by decide +kernel

theorem hc4571 : searchClosed 48 13 {47,53,127,211,383,421,751,761,5051,6007}=true := by decide +kernel

theorem hc4572 : searchClosed 48 13 {47,53,127,211,383,421,751,761,5051,8191}=true := by decide +kernel

theorem hc4573 : searchClosed 48 13 {47,53,127,211,383,421,751,761,6007,6143}=true := by decide +kernel

theorem hc4574 : searchClosed 48 13 {47,53,127,211,383,421,751,761,6007,8191}=true := by decide +kernel

theorem hc4575 : searchClosed 48 13 {47,53,127,211,383,421,751,761,6143,8191}=true := by decide +kernel

theorem hc4576 : searchClosed 48 13 {47,53,127,211,383,421,751,761,5051,6007,8191}=true := by decide +kernel

theorem hc4577 : searchClosed 48 13 {47,53,127,211,383,421,751,761,6007,6143,8191}=true := by decide +kernel

theorem hc4578 : searchClosed 49 12 {47,53,127,211,383,421,751,761}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,751,761}) [{47,53,127,211,383,421,751,761},{47,53,127,211,383,421,751,761,5051},{47,53,127,211,383,421,751,761,6007},{47,53,127,211,383,421,751,761,6143},{47,53,127,211,383,421,751,761,8191},{47,53,127,211,383,421,751,761,5051,6007},{47,53,127,211,383,421,751,761,5051,8191},{47,53,127,211,383,421,751,761,6007,6143},{47,53,127,211,383,421,751,761,6007,8191},{47,53,127,211,383,421,751,761,6143,8191},{47,53,127,211,383,421,751,761,5051,6007,8191},{47,53,127,211,383,421,751,761,6007,6143,8191}] (by decide +kernel) ⟨hc4566,hc4567,hc4568,hc4569,hc4570,hc4571,hc4572,hc4573,hc4574,hc4575,hc4576,hc4577,True.intro⟩

theorem hc4579 : searchClosed 49 12 {47,53,127,211,383,421,751,761,2297}=true := by decide +kernel

theorem hc4580 : searchClosed 50 11 {47,53,127,211,383,421,751,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,751,761}) [{47,53,127,211,383,421,751,761},{47,53,127,211,383,421,751,761,2297}] (by decide +kernel) ⟨hc4578,hc4579,True.intro⟩

theorem hc4581 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531}=true := by decide +kernel

theorem hc4582 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,5051}=true := by decide +kernel

theorem hc4583 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,6007}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
