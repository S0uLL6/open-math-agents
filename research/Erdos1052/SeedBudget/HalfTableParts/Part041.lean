import SeedBudget.HalfTableParts.Part040

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc816 : searchClosed 25 8 {53,107,127}=true := by decide +kernel

theorem hc817 : searchClosed 24 9 {53,107,127,211}=true := by decide +kernel

theorem hc818 : searchClosed 24 9 {53,107,127,211,421}=true := by decide +kernel

theorem hc819 : searchClosed 25 8 {53,107,127,211}=true := close_split (k:=24) (L:=8) (P:={53,107,127,211}) [{53,107,127,211},{53,107,127,211,421}] (by decide +kernel) ⟨hc817,hc818,True.intro⟩

theorem hc820 : searchClosed 26 7 {53,107,127}=true := close_split (k:=25) (L:=7) (P:={53,107,127}) [{53,107,127},{53,107,127,211}] (by decide +kernel) ⟨hc816,hc819,True.intro⟩

theorem hc821 : searchClosed 27 6 {53}=true := close_split (k:=26) (L:=6) (P:={53}) [{53},{53,71},{53,107},{53,127},{53,71,127},{53,107,127}] (by decide +kernel) ⟨hc727,hc750,hc753,hc783,hc815,hc820,True.intro⟩

theorem hc822 : searchClosed 23 10 {47,53}=true := by decide +kernel

theorem hc823 : searchClosed 23 10 {47,53,563}=true := by decide +kernel

theorem hc824 : searchClosed 23 10 {47,53,751}=true := by decide +kernel

theorem hc825 : searchClosed 23 10 {47,53,953}=true := by decide +kernel

theorem hc826 : searchClosed 23 10 {47,53,751,953}=true := by decide +kernel

theorem hc827 : searchClosed 24 9 {47,53}=true := close_split (k:=23) (L:=9) (P:={47,53}) [{47,53},{47,53,563},{47,53,751},{47,53,953},{47,53,751,953}] (by decide +kernel) ⟨hc822,hc823,hc824,hc825,hc826,True.intro⟩

theorem hc828 : searchClosed 24 9 {47,53,281}=true := by decide +kernel

theorem hc829 : searchClosed 23 10 {47,53,317}=true := by decide +kernel

theorem hc830 : searchClosed 23 10 {47,53,317,563}=true := by decide +kernel

theorem hc831 : searchClosed 23 10 {47,53,317,751}=true := by decide +kernel

theorem hc832 : searchClosed 24 9 {47,53,317}=true := close_split (k:=23) (L:=9) (P:={47,53,317}) [{47,53,317},{47,53,317,563},{47,53,317,751}] (by decide +kernel) ⟨hc829,hc830,hc831,True.intro⟩

theorem hc833 : searchClosed 23 10 {47,53,383}=true := by decide +kernel

theorem hc834 : searchClosed 23 10 {47,53,383,563}=true := by decide +kernel

theorem hc835 : searchClosed 23 10 {47,53,383,751}=true := by decide +kernel

theorem hc836 : searchClosed 24 9 {47,53,383}=true := close_split (k:=23) (L:=9) (P:={47,53,383}) [{47,53,383},{47,53,383,563},{47,53,383,751}] (by decide +kernel) ⟨hc833,hc834,hc835,True.intro⟩

theorem hc837 : searchClosed 24 9 {47,53,281,317}=true := by decide +kernel

theorem hc838 : searchClosed 24 9 {47,53,281,383}=true := by decide +kernel

theorem hc839 : searchClosed 23 10 {47,53,317,383}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
