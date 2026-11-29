import SeedBudget.SevenTableParts.Part0038

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc840 : searchClosed 50 11 {47,71,127,283,383,751,1151,1531,1697}=true := by decide +kernel

theorem hc841 : searchClosed 50 11 {47,71,127,283,383,751,1523,1531,1697}=true := by decide +kernel

theorem hc842 : searchClosed 51 10 {47,71,127,283,383,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383,751}) [{47,71,127,283,383,751},{47,71,127,283,383,751,1151},{47,71,127,283,383,751,1523},{47,71,127,283,383,751,1531},{47,71,127,283,383,751,1697},{47,71,127,283,383,751,1151,1523},{47,71,127,283,383,751,1151,1531},{47,71,127,283,383,751,1151,1697},{47,71,127,283,383,751,1523,1531},{47,71,127,283,383,751,1523,1697},{47,71,127,283,383,751,1531,1697},{47,71,127,283,383,751,1151,1523,1531},{47,71,127,283,383,751,1151,1531,1697},{47,71,127,283,383,751,1523,1531,1697}] (by decide +kernel) ⟨hc828,hc829,hc830,hc831,hc832,hc833,hc834,hc835,hc836,hc837,hc838,hc839,hc840,hc841,True.intro⟩

theorem hc843 : searchClosed 50 11 {47,71,127,283,383,761}=true := by decide +kernel

theorem hc844 : searchClosed 50 11 {47,71,127,283,383,761,1151}=true := by decide +kernel

theorem hc845 : searchClosed 50 11 {47,71,127,283,383,761,1531}=true := by decide +kernel

theorem hc846 : searchClosed 50 11 {47,71,127,283,383,761,1697}=true := by decide +kernel

theorem hc847 : searchClosed 50 11 {47,71,127,283,383,761,1151,1531}=true := by decide +kernel

theorem hc848 : searchClosed 50 11 {47,71,127,283,383,761,1531,1697}=true := by decide +kernel

theorem hc849 : searchClosed 51 10 {47,71,127,283,383,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,283,383,761}) [{47,71,127,283,383,761},{47,71,127,283,383,761,1151},{47,71,127,283,383,761,1531},{47,71,127,283,383,761,1697},{47,71,127,283,383,761,1151,1531},{47,71,127,283,383,761,1531,1697}] (by decide +kernel) ⟨hc843,hc844,hc845,hc846,hc847,hc848,True.intro⟩

theorem hc850 : searchClosed 51 10 {47,71,127,283,383,863}=true := by decide +kernel

theorem hc851 : searchClosed 50 11 {47,71,127,283,383,563,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
