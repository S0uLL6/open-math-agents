import SeedBudget.SevenTableParts.Part0069

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1212 : searchClosed 50 11 {47,71,127,191,281,283,383,1523,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,281,283,383,1523,1531}) [{47,71,127,191,281,283,383,1523,1531},{47,71,127,191,281,283,383,1523,1531,3061}] (by decide +kernel) ⟨hc1202,hc1211,True.intro⟩

theorem hc1213 : searchClosed 49 12 {47,71,127,191,281,283,383,1531,1697}=true := by decide +kernel

theorem hc1214 : searchClosed 49 12 {47,71,127,191,281,283,383,1531,1697,3061}=true := by decide +kernel

theorem hc1215 : searchClosed 50 11 {47,71,127,191,281,283,383,1531,1697}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,281,283,383,1531,1697}) [{47,71,127,191,281,283,383,1531,1697},{47,71,127,191,281,283,383,1531,1697,3061}] (by decide +kernel) ⟨hc1213,hc1214,True.intro⟩

theorem hc1216 : searchClosed 49 12 {47,71,127,191,281,283,383,1123,1523,1531}=true := by decide +kernel

theorem hc1217 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1523,1531,3061}=true := by decide +kernel

theorem hc1218 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1523,1531,3061,6091}=true := by decide +kernel

theorem hc1219 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1523,1531,3061,6121}=true := by decide +kernel

theorem hc1220 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1523,1531,3061,8191}=true := by decide +kernel

theorem hc1221 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc1222 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc1223 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1523,1531,3061,6121,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
