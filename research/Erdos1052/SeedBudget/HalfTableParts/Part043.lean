import SeedBudget.HalfTableParts.Part042

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc864 : searchClosed 23 10 {47,53,211,421,751}=true := by decide +kernel

theorem hc865 : searchClosed 24 9 {47,53,211,421}=true := close_split (k:=23) (L:=9) (P:={47,53,211,421}) [{47,53,211,421},{47,53,211,421,563},{47,53,211,421,751}] (by decide +kernel) ⟨hc862,hc863,hc864,True.intro⟩

theorem hc866 : searchClosed 22 11 {47,53,211,281,383}=true := by decide +kernel

theorem hc867 : searchClosed 22 11 {47,53,211,281,383,1123}=true := by decide +kernel

theorem hc868 : searchClosed 22 11 {47,53,211,281,383,1531}=true := by decide +kernel

theorem hc869 : searchClosed 22 11 {47,53,211,281,383,1123,1531}=true := by decide +kernel

theorem hc870 : searchClosed 23 10 {47,53,211,281,383}=true := close_split (k:=22) (L:=10) (P:={47,53,211,281,383}) [{47,53,211,281,383},{47,53,211,281,383,1123},{47,53,211,281,383,1531},{47,53,211,281,383,1123,1531}] (by decide +kernel) ⟨hc866,hc867,hc868,hc869,True.intro⟩

theorem hc871 : searchClosed 24 9 {47,53,211,281,383}=true := close_split (k:=23) (L:=9) (P:={47,53,211,281,383}) [{47,53,211,281,383}] (by decide +kernel) ⟨hc870,True.intro⟩

theorem hc872 : searchClosed 24 9 {47,53,211,281,421}=true := by decide +kernel

theorem hc873 : searchClosed 23 10 {47,53,211,383,421}=true := by decide +kernel

theorem hc874 : searchClosed 22 11 {47,53,211,383,421,563}=true := by decide +kernel

theorem hc875 : searchClosed 22 11 {47,53,211,383,421,563,1531}=true := by decide +kernel

theorem hc876 : searchClosed 23 10 {47,53,211,383,421,563}=true := close_split (k:=22) (L:=10) (P:={47,53,211,383,421,563}) [{47,53,211,383,421,563},{47,53,211,383,421,563,1531}] (by decide +kernel) ⟨hc874,hc875,True.intro⟩

theorem hc877 : searchClosed 23 10 {47,53,211,383,421,751}=true := by decide +kernel

theorem hc878 : searchClosed 24 9 {47,53,211,383,421}=true := close_split (k:=23) (L:=9) (P:={47,53,211,383,421}) [{47,53,211,383,421},{47,53,211,383,421,563},{47,53,211,383,421,751}] (by decide +kernel) ⟨hc873,hc876,hc877,True.intro⟩

theorem hc879 : searchClosed 22 11 {47,53,211,281,383,421}=true := by decide +kernel

theorem hc880 : searchClosed 22 11 {47,53,211,281,383,421,1123}=true := by decide +kernel

theorem hc881 : searchClosed 22 11 {47,53,211,281,383,421,1531}=true := by decide +kernel

theorem hc882 : searchClosed 22 11 {47,53,211,281,383,421,1123,1531}=true := by decide +kernel

theorem hc883 : searchClosed 23 10 {47,53,211,281,383,421}=true := close_split (k:=22) (L:=10) (P:={47,53,211,281,383,421}) [{47,53,211,281,383,421},{47,53,211,281,383,421,1123},{47,53,211,281,383,421,1531},{47,53,211,281,383,421,1123,1531}] (by decide +kernel) ⟨hc879,hc880,hc881,hc882,True.intro⟩

theorem hc884 : searchClosed 24 9 {47,53,211,281,383,421}=true := close_split (k:=23) (L:=9) (P:={47,53,211,281,383,421}) [{47,53,211,281,383,421}] (by decide +kernel) ⟨hc883,True.intro⟩

theorem hc885 : searchClosed 25 8 {47,53,211}=true := close_split (k:=24) (L:=8) (P:={47,53,211}) [{47,53,211},{47,53,211,281},{47,53,211,383},{47,53,211,421},{47,53,211,281,383},{47,53,211,281,421},{47,53,211,383,421},{47,53,211,281,383,421}] (by decide +kernel) ⟨hc856,hc857,hc861,hc865,hc871,hc872,hc878,hc884,True.intro⟩

theorem hc886 : searchClosed 23 10 {47,53,191,211}=true := by decide +kernel

theorem hc887 : searchClosed 23 10 {47,53,191,211,563}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
