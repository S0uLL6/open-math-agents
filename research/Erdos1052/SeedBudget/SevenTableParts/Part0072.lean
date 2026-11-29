import SeedBudget.SevenTableParts.Part0071

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1236 : searchClosed 49 12 {47,71,127,191,281,283,383,761,1123,1531}=true := by decide +kernel

theorem hc1237 : searchClosed 49 12 {47,71,127,191,281,283,383,761,1123,1531,3061}=true := by decide +kernel

theorem hc1238 : searchClosed 50 11 {47,71,127,191,281,283,383,761,1123,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,281,283,383,761,1123,1531}) [{47,71,127,191,281,283,383,761,1123,1531},{47,71,127,191,281,283,383,761,1123,1531,3061}] (by decide +kernel) ⟨hc1236,hc1237,True.intro⟩

theorem hc1239 : searchClosed 51 10 {47,71,127,191,281,283,383,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,281,283,383,761}) [{47,71,127,191,281,283,383,761},{47,71,127,191,281,283,383,761,1123},{47,71,127,191,281,283,383,761,1531},{47,71,127,191,281,283,383,761,1123,1531}] (by decide +kernel) ⟨hc1231,hc1232,hc1235,hc1238,True.intro⟩

theorem hc1240 : searchClosed 52 9 {47,71,127,191,281,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,281,283,383}) [{47,71,127,191,281,283,383},{47,71,127,191,281,283,383,761}] (by decide +kernel) ⟨hc1230,hc1239,True.intro⟩

theorem hc1241 : searchClosed 53 8 {47,71,127,191}=true := close_split (k:=52) (L:=8) (P:={47,71,127,191}) [{47,71,127,191},{47,71,127,191,281},{47,71,127,191,283},{47,71,127,191,383},{47,71,127,191,431},{47,71,127,191,281,283},{47,71,127,191,281,383},{47,71,127,191,283,383},{47,71,127,191,283,431},{47,71,127,191,281,283,383}] (by decide +kernel) ⟨hc931,hc944,hc972,hc1013,hc1016,hc1033,hc1048,hc1118,hc1121,hc1240,True.intro⟩

theorem hc1242 : searchClosed 54 7 {47,71,127}=true := close_split (k:=53) (L:=7) (P:={47,71,127}) [{47,71,127},{47,71,127,191}] (by decide +kernel) ⟨hc922,hc1241,True.intro⟩

theorem hc1243 : searchClosed 51 10 {47,107,127}=true := by decide +kernel

theorem hc1244 : searchClosed 51 10 {47,107,127,563}=true := by decide +kernel

theorem hc1245 : searchClosed 51 10 {47,107,127,641}=true := by decide +kernel

theorem hc1246 : searchClosed 50 11 {47,107,127,751}=true := by decide +kernel

theorem hc1247 : searchClosed 50 11 {47,107,127,751,1151}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
