import SeedBudget.SevenTableParts.Part0032

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc720 : searchClosed 50 11 {47,71,127,383,563}=true := by decide +kernel

theorem hc721 : searchClosed 50 11 {47,71,127,383,563,1151}=true := by decide +kernel

theorem hc722 : searchClosed 50 11 {47,71,127,383,563,1277}=true := by decide +kernel

theorem hc723 : searchClosed 50 11 {47,71,127,383,563,1523}=true := by decide +kernel

theorem hc724 : searchClosed 50 11 {47,71,127,383,563,1531}=true := by decide +kernel

theorem hc725 : searchClosed 50 11 {47,71,127,383,563,1151,1531}=true := by decide +kernel

theorem hc726 : searchClosed 50 11 {47,71,127,383,563,1277,1531}=true := by decide +kernel

theorem hc727 : searchClosed 50 11 {47,71,127,383,563,1523,1531}=true := by decide +kernel

theorem hc728 : searchClosed 51 10 {47,71,127,383,563}=true := close_split (k:=50) (L:=10) (P:={47,71,127,383,563}) [{47,71,127,383,563},{47,71,127,383,563,1151},{47,71,127,383,563,1277},{47,71,127,383,563,1523},{47,71,127,383,563,1531},{47,71,127,383,563,1151,1531},{47,71,127,383,563,1277,1531},{47,71,127,383,563,1523,1531}] (by decide +kernel) ⟨hc720,hc721,hc722,hc723,hc724,hc725,hc726,hc727,True.intro⟩

theorem hc729 : searchClosed 50 11 {47,71,127,383,751}=true := by decide +kernel

theorem hc730 : searchClosed 50 11 {47,71,127,383,751,1151}=true := by decide +kernel

theorem hc731 : searchClosed 50 11 {47,71,127,383,751,1277}=true := by decide +kernel

theorem hc732 : searchClosed 50 11 {47,71,127,383,751,1523}=true := by decide +kernel

theorem hc733 : searchClosed 50 11 {47,71,127,383,751,1531}=true := by decide +kernel

theorem hc734 : searchClosed 50 11 {47,71,127,383,751,1151,1523}=true := by decide +kernel

theorem hc735 : searchClosed 50 11 {47,71,127,383,751,1151,1531}=true := by decide +kernel

theorem hc736 : searchClosed 50 11 {47,71,127,383,751,1277,1523}=true := by decide +kernel

theorem hc737 : searchClosed 50 11 {47,71,127,383,751,1277,1531}=true := by decide +kernel

theorem hc738 : searchClosed 50 11 {47,71,127,383,751,1523,1531}=true := by decide +kernel

theorem hc739 : searchClosed 50 11 {47,71,127,383,751,1151,1523,1531}=true := by decide +kernel

theorem hc740 : searchClosed 50 11 {47,71,127,383,751,1277,1523,1531}=true := by decide +kernel

theorem hc741 : searchClosed 51 10 {47,71,127,383,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,383,751}) [{47,71,127,383,751},{47,71,127,383,751,1151},{47,71,127,383,751,1277},{47,71,127,383,751,1523},{47,71,127,383,751,1531},{47,71,127,383,751,1151,1523},{47,71,127,383,751,1151,1531},{47,71,127,383,751,1277,1523},{47,71,127,383,751,1277,1531},{47,71,127,383,751,1523,1531},{47,71,127,383,751,1151,1523,1531},{47,71,127,383,751,1277,1523,1531}] (by decide +kernel) ⟨hc729,hc730,hc731,hc732,hc733,hc734,hc735,hc736,hc737,hc738,hc739,hc740,True.intro⟩

theorem hc742 : searchClosed 51 10 {47,71,127,383,761}=true := by decide +kernel

theorem hc743 : searchClosed 51 10 {47,71,127,383,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
