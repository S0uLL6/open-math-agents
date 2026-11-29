import SeedBudget.HalfTableParts.Part035

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc696 : searchClosed 23 10 {47,71,107,127,751}=true := by decide +kernel

theorem hc697 : searchClosed 24 9 {47,71,107,127}=true := close_split (k:=23) (L:=9) (P:={47,71,107,127}) [{47,71,107,127},{47,71,107,127,751}] (by decide +kernel) ⟨hc695,hc696,True.intro⟩

theorem hc698 : searchClosed 23 10 {47,71,107,127,283}=true := by decide +kernel

theorem hc699 : searchClosed 23 10 {47,71,107,127,283,751}=true := by decide +kernel

theorem hc700 : searchClosed 24 9 {47,71,107,127,283}=true := close_split (k:=23) (L:=9) (P:={47,71,107,127,283}) [{47,71,107,127,283},{47,71,107,127,283,751}] (by decide +kernel) ⟨hc698,hc699,True.intro⟩

theorem hc701 : searchClosed 25 8 {47,71,107,127}=true := close_split (k:=24) (L:=8) (P:={47,71,107,127}) [{47,71,107,127},{47,71,107,127,283}] (by decide +kernel) ⟨hc697,hc700,True.intro⟩

theorem hc702 : searchClosed 26 7 {47,71,107,127}=true := close_split (k:=25) (L:=7) (P:={47,71,107,127}) [{47,71,107,127}] (by decide +kernel) ⟨hc701,True.intro⟩

theorem hc703 : searchClosed 27 6 {47}=true := close_split (k:=26) (L:=6) (P:={47}) [{47},{47,71},{47,107},{47,127},{47,71,107},{47,71,127},{47,107,127},{47,71,107,127}] (by decide +kernel) ⟨hc127,hc215,hc236,hc356,hc360,hc636,hc694,hc702,True.intro⟩

theorem hc704 : searchClosed 24 9 {53}=true := by decide +kernel

theorem hc705 : searchClosed 24 9 {53,317}=true := by decide +kernel

theorem hc706 : searchClosed 24 9 {53,383}=true := by decide +kernel

theorem hc707 : searchClosed 24 9 {53,431}=true := by decide +kernel

theorem hc708 : searchClosed 24 9 {53,317,383}=true := by decide +kernel

theorem hc709 : searchClosed 25 8 {53}=true := close_split (k:=24) (L:=8) (P:={53}) [{53},{53,317},{53,383},{53,431},{53,317,383}] (by decide +kernel) ⟨hc704,hc705,hc706,hc707,hc708,True.intro⟩

theorem hc710 : searchClosed 24 9 {53,191}=true := by decide +kernel

theorem hc711 : searchClosed 24 9 {53,191,317}=true := by decide +kernel

theorem hc712 : searchClosed 24 9 {53,191,383}=true := by decide +kernel

theorem hc713 : searchClosed 24 9 {53,191,317,383}=true := by decide +kernel

theorem hc714 : searchClosed 25 8 {53,191}=true := close_split (k:=24) (L:=8) (P:={53,191}) [{53,191},{53,191,317},{53,191,383},{53,191,317,383}] (by decide +kernel) ⟨hc710,hc711,hc712,hc713,True.intro⟩

theorem hc715 : searchClosed 24 9 {53,211}=true := by decide +kernel

theorem hc716 : searchClosed 24 9 {53,211,383}=true := by decide +kernel

theorem hc717 : searchClosed 24 9 {53,211,421}=true := by decide +kernel

theorem hc718 : searchClosed 24 9 {53,211,431}=true := by decide +kernel

theorem hc719 : searchClosed 24 9 {53,211,383,421}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
