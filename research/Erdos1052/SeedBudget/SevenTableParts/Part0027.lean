import SeedBudget.SevenTableParts.Part0026

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc576 : searchClosed 50 11 {47,127,191,383,431,1523,1531,1723}=true := by decide +kernel

theorem hc577 : searchClosed 51 10 {47,127,191,383,431}=true := close_split (k:=50) (L:=10) (P:={47,127,191,383,431}) [{47,127,191,383,431},{47,127,191,383,431,1523},{47,127,191,383,431,1531},{47,127,191,383,431,1723},{47,127,191,383,431,1523,1531},{47,127,191,383,431,1523,1723},{47,127,191,383,431,1531,1723},{47,127,191,383,431,1523,1531,1723}] (by decide +kernel) ⟨hc569,hc570,hc571,hc572,hc573,hc574,hc575,hc576,True.intro⟩

theorem hc578 : searchClosed 51 10 {47,127,191,383,431,563}=true := by decide +kernel

theorem hc579 : searchClosed 50 11 {47,127,191,383,431,751}=true := by decide +kernel

theorem hc580 : searchClosed 50 11 {47,127,191,383,431,751,1523}=true := by decide +kernel

theorem hc581 : searchClosed 50 11 {47,127,191,383,431,751,1531}=true := by decide +kernel

theorem hc582 : searchClosed 50 11 {47,127,191,383,431,751,1723}=true := by decide +kernel

theorem hc583 : searchClosed 50 11 {47,127,191,383,431,751,1523,1531}=true := by decide +kernel

theorem hc584 : searchClosed 50 11 {47,127,191,383,431,751,1523,1723}=true := by decide +kernel

theorem hc585 : searchClosed 50 11 {47,127,191,383,431,751,1531,1723}=true := by decide +kernel

theorem hc586 : searchClosed 50 11 {47,127,191,383,431,751,1523,1531,1723}=true := by decide +kernel

theorem hc587 : searchClosed 51 10 {47,127,191,383,431,751}=true := close_split (k:=50) (L:=10) (P:={47,127,191,383,431,751}) [{47,127,191,383,431,751},{47,127,191,383,431,751,1523},{47,127,191,383,431,751,1531},{47,127,191,383,431,751,1723},{47,127,191,383,431,751,1523,1531},{47,127,191,383,431,751,1523,1723},{47,127,191,383,431,751,1531,1723},{47,127,191,383,431,751,1523,1531,1723}] (by decide +kernel) ⟨hc579,hc580,hc581,hc582,hc583,hc584,hc585,hc586,True.intro⟩

theorem hc588 : searchClosed 51 10 {47,127,191,383,431,761}=true := by decide +kernel

theorem hc589 : searchClosed 51 10 {47,127,191,383,431,751,761}=true := by decide +kernel

theorem hc590 : searchClosed 52 9 {47,127,191,383,431}=true := close_split (k:=51) (L:=9) (P:={47,127,191,383,431}) [{47,127,191,383,431},{47,127,191,383,431,563},{47,127,191,383,431,751},{47,127,191,383,431,761},{47,127,191,383,431,751,761}] (by decide +kernel) ⟨hc577,hc578,hc587,hc588,hc589,True.intro⟩

theorem hc591 : searchClosed 50 11 {47,127,191,281,383,431}=true := by decide +kernel

theorem hc592 : searchClosed 50 11 {47,127,191,281,383,431,1123}=true := by decide +kernel

theorem hc593 : searchClosed 50 11 {47,127,191,281,383,431,1531}=true := by decide +kernel

theorem hc594 : searchClosed 50 11 {47,127,191,281,383,431,1723}=true := by decide +kernel

theorem hc595 : searchClosed 50 11 {47,127,191,281,383,431,1123,1531}=true := by decide +kernel

theorem hc596 : searchClosed 50 11 {47,127,191,281,383,431,1123,1723}=true := by decide +kernel

theorem hc597 : searchClosed 50 11 {47,127,191,281,383,431,1531,1723}=true := by decide +kernel

theorem hc598 : searchClosed 50 11 {47,127,191,281,383,431,1123,1531,1723}=true := by decide +kernel

theorem hc599 : searchClosed 51 10 {47,127,191,281,383,431}=true := close_split (k:=50) (L:=10) (P:={47,127,191,281,383,431}) [{47,127,191,281,383,431},{47,127,191,281,383,431,1123},{47,127,191,281,383,431,1531},{47,127,191,281,383,431,1723},{47,127,191,281,383,431,1123,1531},{47,127,191,281,383,431,1123,1723},{47,127,191,281,383,431,1531,1723},{47,127,191,281,383,431,1123,1531,1723}] (by decide +kernel) ⟨hc591,hc592,hc593,hc594,hc595,hc596,hc597,hc598,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
