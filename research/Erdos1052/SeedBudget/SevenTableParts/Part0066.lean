import SeedBudget.SevenTableParts.Part0065

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1164 : searchClosed 49 12 {47,71,127,191,281,283,383,1531,3061,3371}=true := by decide +kernel

theorem hc1165 : searchClosed 50 11 {47,71,127,191,281,283,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,281,283,383,1531}) [{47,71,127,191,281,283,383,1531},{47,71,127,191,281,283,383,1531,3061},{47,71,127,191,281,283,383,1531,3371},{47,71,127,191,281,283,383,1531,3061,3371}] (by decide +kernel) ⟨hc1145,hc1162,hc1163,hc1164,True.intro⟩

theorem hc1166 : searchClosed 50 11 {47,71,127,191,281,283,383,1697}=true := by decide +kernel

theorem hc1167 : searchClosed 50 11 {47,71,127,191,281,283,383,1123,1523}=true := by decide +kernel

theorem hc1168 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531}=true := by decide +kernel

theorem hc1169 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,4583}=true := by decide +kernel

theorem hc1170 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,6143}=true := by decide +kernel

theorem hc1171 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,6737}=true := by decide +kernel

theorem hc1172 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,6791}=true := by decide +kernel

theorem hc1173 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,8191}=true := by decide +kernel

theorem hc1174 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,4583,8191}=true := by decide +kernel

theorem hc1175 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,6143,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
