import SeedBudget.SevenTableParts.Part0040

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc864 : searchClosed 52 9 {47,71,127,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,283,383}) [{47,71,127,283,383},{47,71,127,283,383,563},{47,71,127,283,383,751},{47,71,127,283,383,761},{47,71,127,283,383,863},{47,71,127,283,383,563,761},{47,71,127,283,383,751,761},{47,71,127,283,383,751,863}] (by decide +kernel) ⟨hc816,hc827,hc842,hc849,hc850,hc855,hc862,hc863,True.intro⟩

theorem hc865 : searchClosed 51 10 {47,71,127,283,431}=true := by decide +kernel

theorem hc866 : searchClosed 51 10 {47,71,127,283,431,563}=true := by decide +kernel

theorem hc867 : searchClosed 51 10 {47,71,127,283,431,751}=true := by decide +kernel

theorem hc868 : searchClosed 51 10 {47,71,127,283,431,761}=true := by decide +kernel

theorem hc869 : searchClosed 51 10 {47,71,127,283,431,751,761}=true := by decide +kernel

theorem hc870 : searchClosed 52 9 {47,71,127,283,431}=true := close_split (k:=51) (L:=9) (P:={47,71,127,283,431}) [{47,71,127,283,431},{47,71,127,283,431,563},{47,71,127,283,431,751},{47,71,127,283,431,761},{47,71,127,283,431,751,761}] (by decide +kernel) ⟨hc865,hc866,hc867,hc868,hc869,True.intro⟩

theorem hc871 : searchClosed 51 10 {47,71,127,383,431}=true := by decide +kernel

theorem hc872 : searchClosed 51 10 {47,71,127,383,431,751}=true := by decide +kernel

theorem hc873 : searchClosed 52 9 {47,71,127,383,431}=true := close_split (k:=51) (L:=9) (P:={47,71,127,383,431}) [{47,71,127,383,431},{47,71,127,383,431,751}] (by decide +kernel) ⟨hc871,hc872,True.intro⟩

theorem hc874 : searchClosed 50 11 {47,71,127,281,283,383}=true := by decide +kernel

theorem hc875 : searchClosed 50 11 {47,71,127,281,283,383,1123}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
