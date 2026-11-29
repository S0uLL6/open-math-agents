import SeedBudget.SevenTableParts.Part0051

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc996 : searchClosed 50 11 {47,71,127,191,383,751,1151}=true := by decide +kernel

theorem hc997 : searchClosed 50 11 {47,71,127,191,383,751,1277}=true := by decide +kernel

theorem hc998 : searchClosed 50 11 {47,71,127,191,383,751,1523}=true := by decide +kernel

theorem hc999 : searchClosed 50 11 {47,71,127,191,383,751,1531}=true := by decide +kernel

theorem hc1000 : searchClosed 50 11 {47,71,127,191,383,751,1151,1531}=true := by decide +kernel

theorem hc1001 : searchClosed 50 11 {47,71,127,191,383,751,1277,1531}=true := by decide +kernel

theorem hc1002 : searchClosed 50 11 {47,71,127,191,383,751,1523,1531}=true := by decide +kernel

theorem hc1003 : searchClosed 51 10 {47,71,127,191,383,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,383,751}) [{47,71,127,191,383,751},{47,71,127,191,383,751,1151},{47,71,127,191,383,751,1277},{47,71,127,191,383,751,1523},{47,71,127,191,383,751,1531},{47,71,127,191,383,751,1151,1531},{47,71,127,191,383,751,1277,1531},{47,71,127,191,383,751,1523,1531}] (by decide +kernel) ⟨hc995,hc996,hc997,hc998,hc999,hc1000,hc1001,hc1002,True.intro⟩

theorem hc1004 : searchClosed 50 11 {47,71,127,191,383,761}=true := by decide +kernel

theorem hc1005 : searchClosed 50 11 {47,71,127,191,383,761,1531}=true := by decide +kernel

theorem hc1006 : searchClosed 51 10 {47,71,127,191,383,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,383,761}) [{47,71,127,191,383,761},{47,71,127,191,383,761,1531}] (by decide +kernel) ⟨hc1004,hc1005,True.intro⟩

theorem hc1007 : searchClosed 50 11 {47,71,127,191,383,563,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
