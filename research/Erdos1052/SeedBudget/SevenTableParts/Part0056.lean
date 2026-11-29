import SeedBudget.SevenTableParts.Part0055

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1044 : searchClosed 50 11 {47,71,127,191,281,383,761,1123}=true := by decide +kernel

theorem hc1045 : searchClosed 50 11 {47,71,127,191,281,383,761,1531}=true := by decide +kernel

theorem hc1046 : searchClosed 50 11 {47,71,127,191,281,383,761,1123,1531}=true := by decide +kernel

theorem hc1047 : searchClosed 51 10 {47,71,127,191,281,383,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,281,383,761}) [{47,71,127,191,281,383,761},{47,71,127,191,281,383,761,1123},{47,71,127,191,281,383,761,1531},{47,71,127,191,281,383,761,1123,1531}] (by decide +kernel) ⟨hc1043,hc1044,hc1045,hc1046,True.intro⟩

theorem hc1048 : searchClosed 52 9 {47,71,127,191,281,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,281,383}) [{47,71,127,191,281,383},{47,71,127,191,281,383,761}] (by decide +kernel) ⟨hc1042,hc1047,True.intro⟩

theorem hc1049 : searchClosed 50 11 {47,71,127,191,283,383}=true := by decide +kernel

theorem hc1050 : searchClosed 50 11 {47,71,127,191,283,383,1151}=true := by decide +kernel

theorem hc1051 : searchClosed 50 11 {47,71,127,191,283,383,1523}=true := by decide +kernel

theorem hc1052 : searchClosed 50 11 {47,71,127,191,283,383,1531}=true := by decide +kernel

theorem hc1053 : searchClosed 50 11 {47,71,127,191,283,383,1697}=true := by decide +kernel

theorem hc1054 : searchClosed 50 11 {47,71,127,191,283,383,1151,1531}=true := by decide +kernel

theorem hc1055 : searchClosed 50 11 {47,71,127,191,283,383,1523,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
