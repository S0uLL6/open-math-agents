import SeedBudget.SevenTableParts.Part0068

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1200 : searchClosed 50 11 {47,71,127,191,281,283,383,1123,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,281,283,383,1123,1531}) [{47,71,127,191,281,283,383,1123,1531},{47,71,127,191,281,283,383,1123,1531,3061}] (by decide +kernel) ⟨hc1178,hc1199,True.intro⟩

theorem hc1201 : searchClosed 50 11 {47,71,127,191,281,283,383,1123,1697}=true := by decide +kernel

theorem hc1202 : searchClosed 49 12 {47,71,127,191,281,283,383,1523,1531}=true := by decide +kernel

theorem hc1203 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061}=true := by decide +kernel

theorem hc1204 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061,6091}=true := by decide +kernel

theorem hc1205 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061,6121}=true := by decide +kernel

theorem hc1206 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061,8191}=true := by decide +kernel

theorem hc1207 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc1208 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc1209 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1210 : searchClosed 48 13 {47,71,127,191,281,283,383,1523,1531,3061,6091,6121,8191}=true := by decide +kernel

theorem hc1211 : searchClosed 49 12 {47,71,127,191,281,283,383,1523,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,71,127,191,281,283,383,1523,1531,3061}) [{47,71,127,191,281,283,383,1523,1531,3061},{47,71,127,191,281,283,383,1523,1531,3061,6091},{47,71,127,191,281,283,383,1523,1531,3061,6121},{47,71,127,191,281,283,383,1523,1531,3061,8191},{47,71,127,191,281,283,383,1523,1531,3061,6091,6121},{47,71,127,191,281,283,383,1523,1531,3061,6091,8191},{47,71,127,191,281,283,383,1523,1531,3061,6121,8191},{47,71,127,191,281,283,383,1523,1531,3061,6091,6121,8191}] (by decide +kernel) ⟨hc1203,hc1204,hc1205,hc1206,hc1207,hc1208,hc1209,hc1210,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
