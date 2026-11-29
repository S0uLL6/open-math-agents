import SeedBudget.SevenTableParts.Part0352

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3780 : searchClosed 50 11 {47,53,127,191,281,383,1123,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,281,383,1123,1531}) [{47,53,127,191,281,383,1123,1531},{47,53,127,191,281,383,1123,1531,3061},{47,53,127,191,281,383,1123,1531,3391},{47,53,127,191,281,383,1123,1531,3061,3391}] (by decide +kernel) ⟨hc3768,hc3769,hc3770,hc3779,True.intro⟩

theorem hc3781 : searchClosed 51 10 {47,53,127,191,281,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,281,383}) [{47,53,127,191,281,383},{47,53,127,191,281,383,1123},{47,53,127,191,281,383,1531},{47,53,127,191,281,383,1123,1531}] (by decide +kernel) ⟨hc3751,hc3754,hc3767,hc3780,True.intro⟩

theorem hc3782 : searchClosed 52 9 {47,53,127,191,281,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,281,383}) [{47,53,127,191,281,383}] (by decide +kernel) ⟨hc3781,True.intro⟩

theorem hc3783 : searchClosed 50 11 {47,53,127,191,317,383}=true := by decide +kernel

theorem hc3784 : searchClosed 49 12 {47,53,127,191,317,383,1531}=true := by decide +kernel

theorem hc3785 : searchClosed 49 12 {47,53,127,191,317,383,1531,3061}=true := by decide +kernel

theorem hc3786 : searchClosed 50 11 {47,53,127,191,317,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,317,383,1531}) [{47,53,127,191,317,383,1531},{47,53,127,191,317,383,1531,3061}] (by decide +kernel) ⟨hc3784,hc3785,True.intro⟩

theorem hc3787 : searchClosed 51 10 {47,53,127,191,317,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,317,383}) [{47,53,127,191,317,383},{47,53,127,191,317,383,1531}] (by decide +kernel) ⟨hc3783,hc3786,True.intro⟩

theorem hc3788 : searchClosed 50 11 {47,53,127,191,317,383,751}=true := by decide +kernel

theorem hc3789 : searchClosed 49 12 {47,53,127,191,317,383,751,1531}=true := by decide +kernel

theorem hc3790 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061}=true := by decide +kernel

theorem hc3791 : searchClosed 48 13 {47,53,127,191,317,383,751,1531,3061,6007}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
