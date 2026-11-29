import SeedBudget.HalfTableParts.Part041

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc840 : searchClosed 23 10 {47,53,317,383,751}=true := by decide +kernel

theorem hc841 : searchClosed 24 9 {47,53,317,383}=true := close_split (k:=23) (L:=9) (P:={47,53,317,383}) [{47,53,317,383},{47,53,317,383,751}] (by decide +kernel) ⟨hc839,hc840,True.intro⟩

theorem hc842 : searchClosed 25 8 {47,53}=true := close_split (k:=24) (L:=8) (P:={47,53}) [{47,53},{47,53,281},{47,53,317},{47,53,383},{47,53,281,317},{47,53,281,383},{47,53,317,383}] (by decide +kernel) ⟨hc827,hc828,hc832,hc836,hc837,hc838,hc841,True.intro⟩

theorem hc843 : searchClosed 23 10 {47,53,191}=true := by decide +kernel

theorem hc844 : searchClosed 23 10 {47,53,191,563}=true := by decide +kernel

theorem hc845 : searchClosed 23 10 {47,53,191,751}=true := by decide +kernel

theorem hc846 : searchClosed 24 9 {47,53,191}=true := close_split (k:=23) (L:=9) (P:={47,53,191}) [{47,53,191},{47,53,191,563},{47,53,191,751}] (by decide +kernel) ⟨hc843,hc844,hc845,True.intro⟩

theorem hc847 : searchClosed 24 9 {47,53,191,281}=true := by decide +kernel

theorem hc848 : searchClosed 24 9 {47,53,191,317}=true := by decide +kernel

theorem hc849 : searchClosed 23 10 {47,53,191,383}=true := by decide +kernel

theorem hc850 : searchClosed 23 10 {47,53,191,383,751}=true := by decide +kernel

theorem hc851 : searchClosed 24 9 {47,53,191,383}=true := close_split (k:=23) (L:=9) (P:={47,53,191,383}) [{47,53,191,383},{47,53,191,383,751}] (by decide +kernel) ⟨hc849,hc850,True.intro⟩

theorem hc852 : searchClosed 25 8 {47,53,191}=true := close_split (k:=24) (L:=8) (P:={47,53,191}) [{47,53,191},{47,53,191,281},{47,53,191,317},{47,53,191,383}] (by decide +kernel) ⟨hc846,hc847,hc848,hc851,True.intro⟩

theorem hc853 : searchClosed 23 10 {47,53,211}=true := by decide +kernel

theorem hc854 : searchClosed 23 10 {47,53,211,563}=true := by decide +kernel

theorem hc855 : searchClosed 23 10 {47,53,211,751}=true := by decide +kernel

theorem hc856 : searchClosed 24 9 {47,53,211}=true := close_split (k:=23) (L:=9) (P:={47,53,211}) [{47,53,211},{47,53,211,563},{47,53,211,751}] (by decide +kernel) ⟨hc853,hc854,hc855,True.intro⟩

theorem hc857 : searchClosed 24 9 {47,53,211,281}=true := by decide +kernel

theorem hc858 : searchClosed 23 10 {47,53,211,383}=true := by decide +kernel

theorem hc859 : searchClosed 23 10 {47,53,211,383,563}=true := by decide +kernel

theorem hc860 : searchClosed 23 10 {47,53,211,383,751}=true := by decide +kernel

theorem hc861 : searchClosed 24 9 {47,53,211,383}=true := close_split (k:=23) (L:=9) (P:={47,53,211,383}) [{47,53,211,383},{47,53,211,383,563},{47,53,211,383,751}] (by decide +kernel) ⟨hc858,hc859,hc860,True.intro⟩

theorem hc862 : searchClosed 23 10 {47,53,211,421}=true := by decide +kernel

theorem hc863 : searchClosed 23 10 {47,53,211,421,563}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
