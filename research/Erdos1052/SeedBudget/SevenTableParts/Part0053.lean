import SeedBudget.SevenTableParts.Part0052

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1008 : searchClosed 50 11 {47,71,127,191,383,563,761,1531}=true := by decide +kernel

theorem hc1009 : searchClosed 51 10 {47,71,127,191,383,563,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,383,563,761}) [{47,71,127,191,383,563,761},{47,71,127,191,383,563,761,1531}] (by decide +kernel) ⟨hc1007,hc1008,True.intro⟩

theorem hc1010 : searchClosed 50 11 {47,71,127,191,383,751,761}=true := by decide +kernel

theorem hc1011 : searchClosed 50 11 {47,71,127,191,383,751,761,1531}=true := by decide +kernel

theorem hc1012 : searchClosed 51 10 {47,71,127,191,383,751,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,383,751,761}) [{47,71,127,191,383,751,761},{47,71,127,191,383,751,761,1531}] (by decide +kernel) ⟨hc1010,hc1011,True.intro⟩

theorem hc1013 : searchClosed 52 9 {47,71,127,191,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,383}) [{47,71,127,191,383},{47,71,127,191,383,563},{47,71,127,191,383,751},{47,71,127,191,383,761},{47,71,127,191,383,563,761},{47,71,127,191,383,751,761}] (by decide +kernel) ⟨hc981,hc994,hc1003,hc1006,hc1009,hc1012,True.intro⟩

theorem hc1014 : searchClosed 51 10 {47,71,127,191,431}=true := by decide +kernel

theorem hc1015 : searchClosed 51 10 {47,71,127,191,431,751}=true := by decide +kernel

theorem hc1016 : searchClosed 52 9 {47,71,127,191,431}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,431}) [{47,71,127,191,431},{47,71,127,191,431,751}] (by decide +kernel) ⟨hc1014,hc1015,True.intro⟩

theorem hc1017 : searchClosed 50 11 {47,71,127,191,281,283}=true := by decide +kernel

theorem hc1018 : searchClosed 50 11 {47,71,127,191,281,283,1123}=true := by decide +kernel

theorem hc1019 : searchClosed 50 11 {47,71,127,191,281,283,1151}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
