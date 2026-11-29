import SeedBudget.SevenTableParts.Part0054

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1032 : searchClosed 51 10 {47,71,127,191,281,283,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,281,283,761}) [{47,71,127,191,281,283,761},{47,71,127,191,281,283,761,1123},{47,71,127,191,281,283,761,1697},{47,71,127,191,281,283,761,1123,1697}] (by decide +kernel) ⟨hc1028,hc1029,hc1030,hc1031,True.intro⟩

theorem hc1033 : searchClosed 52 9 {47,71,127,191,281,283}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,281,283}) [{47,71,127,191,281,283},{47,71,127,191,281,283,761}] (by decide +kernel) ⟨hc1027,hc1032,True.intro⟩

theorem hc1034 : searchClosed 50 11 {47,71,127,191,281,383}=true := by decide +kernel

theorem hc1035 : searchClosed 50 11 {47,71,127,191,281,383,1123}=true := by decide +kernel

theorem hc1036 : searchClosed 50 11 {47,71,127,191,281,383,1523}=true := by decide +kernel

theorem hc1037 : searchClosed 50 11 {47,71,127,191,281,383,1531}=true := by decide +kernel

theorem hc1038 : searchClosed 50 11 {47,71,127,191,281,383,1123,1523}=true := by decide +kernel

theorem hc1039 : searchClosed 50 11 {47,71,127,191,281,383,1123,1531}=true := by decide +kernel

theorem hc1040 : searchClosed 50 11 {47,71,127,191,281,383,1523,1531}=true := by decide +kernel

theorem hc1041 : searchClosed 50 11 {47,71,127,191,281,383,1123,1523,1531}=true := by decide +kernel

theorem hc1042 : searchClosed 51 10 {47,71,127,191,281,383}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,281,383}) [{47,71,127,191,281,383},{47,71,127,191,281,383,1123},{47,71,127,191,281,383,1523},{47,71,127,191,281,383,1531},{47,71,127,191,281,383,1123,1523},{47,71,127,191,281,383,1123,1531},{47,71,127,191,281,383,1523,1531},{47,71,127,191,281,383,1123,1523,1531}] (by decide +kernel) ⟨hc1034,hc1035,hc1036,hc1037,hc1038,hc1039,hc1040,hc1041,True.intro⟩

theorem hc1043 : searchClosed 50 11 {47,71,127,191,281,383,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
