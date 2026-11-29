import SeedBudget.SevenTableParts.Part0404

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4584 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,6143}=true := by decide +kernel

theorem hc4585 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,8191}=true := by decide +kernel

theorem hc4586 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,5051,6007}=true := by decide +kernel

theorem hc4587 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,5051,8191}=true := by decide +kernel

theorem hc4588 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,6007,6143}=true := by decide +kernel

theorem hc4589 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,6007,8191}=true := by decide +kernel

theorem hc4590 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,6143,8191}=true := by decide +kernel

theorem hc4591 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,5051,6007,8191}=true := by decide +kernel

theorem hc4592 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,6007,6143,8191}=true := by decide +kernel

theorem hc4593 : searchClosed 49 12 {47,53,127,211,383,421,751,761,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,751,761,1531}) [{47,53,127,211,383,421,751,761,1531},{47,53,127,211,383,421,751,761,1531,5051},{47,53,127,211,383,421,751,761,1531,6007},{47,53,127,211,383,421,751,761,1531,6143},{47,53,127,211,383,421,751,761,1531,8191},{47,53,127,211,383,421,751,761,1531,5051,6007},{47,53,127,211,383,421,751,761,1531,5051,8191},{47,53,127,211,383,421,751,761,1531,6007,6143},{47,53,127,211,383,421,751,761,1531,6007,8191},{47,53,127,211,383,421,751,761,1531,6143,8191},{47,53,127,211,383,421,751,761,1531,5051,6007,8191},{47,53,127,211,383,421,751,761,1531,6007,6143,8191}] (by decide +kernel) ⟨hc4581,hc4582,hc4583,hc4584,hc4585,hc4586,hc4587,hc4588,hc4589,hc4590,hc4591,hc4592,True.intro⟩

theorem hc4594 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061}=true := by decide +kernel

theorem hc4595 : searchClosed 48 13 {47,53,127,211,383,421,751,761,1531,3061,5051}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
