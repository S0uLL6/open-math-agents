import SeedBudget.SevenTableParts.Part0066

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1176 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,6737,8191}=true := by decide +kernel

theorem hc1177 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,6791,8191}=true := by decide +kernel

theorem hc1178 : searchClosed 49 12 {47,71,127,191,281,283,383,1123,1531}=true := close_split (k:=48) (L:=12) (P:={47,71,127,191,281,283,383,1123,1531}) [{47,71,127,191,281,283,383,1123,1531},{47,71,127,191,281,283,383,1123,1531,4583},{47,71,127,191,281,283,383,1123,1531,6143},{47,71,127,191,281,283,383,1123,1531,6737},{47,71,127,191,281,283,383,1123,1531,6791},{47,71,127,191,281,283,383,1123,1531,8191},{47,71,127,191,281,283,383,1123,1531,4583,8191},{47,71,127,191,281,283,383,1123,1531,6143,8191},{47,71,127,191,281,283,383,1123,1531,6737,8191},{47,71,127,191,281,283,383,1123,1531,6791,8191}] (by decide +kernel) ⟨hc1168,hc1169,hc1170,hc1171,hc1172,hc1173,hc1174,hc1175,hc1176,hc1177,True.intro⟩

theorem hc1179 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061}=true := by decide +kernel

theorem hc1180 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,4583}=true := by decide +kernel

theorem hc1181 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,6121}=true := by decide +kernel

theorem hc1182 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,6143}=true := by decide +kernel

theorem hc1183 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,6737}=true := by decide +kernel

theorem hc1184 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,6791}=true := by decide +kernel

theorem hc1185 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,8191}=true := by decide +kernel

theorem hc1186 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,4583,6121}=true := by decide +kernel

theorem hc1187 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,1531,3061,4583,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
