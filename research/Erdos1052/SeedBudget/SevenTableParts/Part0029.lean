import SeedBudget.SevenTableParts.Part0028

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc624 : searchClosed 53 8 {47,71,107,191}=true := close_split (k:=52) (L:=8) (P:={47,71,107,191}) [{47,71,107,191},{47,71,107,191,283}] (by decide +kernel) ⟨hc622,hc623,True.intro⟩

theorem hc625 : searchClosed 54 7 {47,71,107}=true := close_split (k:=53) (L:=7) (P:={47,71,107}) [{47,71,107},{47,71,107,191}] (by decide +kernel) ⟨hc621,hc624,True.intro⟩

theorem hc626 : searchClosed 50 11 {47,71,127}=true := by decide +kernel

theorem hc627 : searchClosed 50 11 {47,71,127,1151}=true := by decide +kernel

theorem hc628 : searchClosed 50 11 {47,71,127,1277}=true := by decide +kernel

theorem hc629 : searchClosed 50 11 {47,71,127,1523}=true := by decide +kernel

theorem hc630 : searchClosed 50 11 {47,71,127,1151,1277}=true := by decide +kernel

theorem hc631 : searchClosed 50 11 {47,71,127,1151,1523}=true := by decide +kernel

theorem hc632 : searchClosed 50 11 {47,71,127,1277,1523}=true := by decide +kernel

theorem hc633 : searchClosed 51 10 {47,71,127}=true := close_split (k:=50) (L:=10) (P:={47,71,127}) [{47,71,127},{47,71,127,1151},{47,71,127,1277},{47,71,127,1523},{47,71,127,1151,1277},{47,71,127,1151,1523},{47,71,127,1277,1523}] (by decide +kernel) ⟨hc626,hc627,hc628,hc629,hc630,hc631,hc632,True.intro⟩

theorem hc634 : searchClosed 51 10 {47,71,127,563}=true := by decide +kernel

theorem hc635 : searchClosed 51 10 {47,71,127,647}=true := by decide +kernel

theorem hc636 : searchClosed 50 11 {47,71,127,751}=true := by decide +kernel

theorem hc637 : searchClosed 50 11 {47,71,127,751,1151}=true := by decide +kernel

theorem hc638 : searchClosed 50 11 {47,71,127,751,1277}=true := by decide +kernel

theorem hc639 : searchClosed 50 11 {47,71,127,751,1523}=true := by decide +kernel

theorem hc640 : searchClosed 50 11 {47,71,127,751,1151,1277}=true := by decide +kernel

theorem hc641 : searchClosed 50 11 {47,71,127,751,1151,1523}=true := by decide +kernel

theorem hc642 : searchClosed 50 11 {47,71,127,751,1277,1523}=true := by decide +kernel

theorem hc643 : searchClosed 51 10 {47,71,127,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,751}) [{47,71,127,751},{47,71,127,751,1151},{47,71,127,751,1277},{47,71,127,751,1523},{47,71,127,751,1151,1277},{47,71,127,751,1151,1523},{47,71,127,751,1277,1523}] (by decide +kernel) ⟨hc636,hc637,hc638,hc639,hc640,hc641,hc642,True.intro⟩

theorem hc644 : searchClosed 51 10 {47,71,127,761}=true := by decide +kernel

theorem hc645 : searchClosed 51 10 {47,71,127,863}=true := by decide +kernel

theorem hc646 : searchClosed 51 10 {47,71,127,563,761}=true := by decide +kernel

theorem hc647 : searchClosed 51 10 {47,71,127,563,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
