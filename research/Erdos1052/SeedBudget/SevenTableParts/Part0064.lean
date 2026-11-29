import SeedBudget.SevenTableParts.Part0063

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1140 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,6791}=true := by decide +kernel

theorem hc1141 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,8191}=true := by decide +kernel

theorem hc1142 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,4583,8191}=true := by decide +kernel

theorem hc1143 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,6143,8191}=true := by decide +kernel

theorem hc1144 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,6791,8191}=true := by decide +kernel

theorem hc1145 : searchClosed 49 12 {47,71,127,191,281,283,383,1531}=true := close_split (k:=48) (L:=12) (P:={47,71,127,191,281,283,383,1531}) [{47,71,127,191,281,283,383,1531},{47,71,127,191,281,283,383,1531,4583},{47,71,127,191,281,283,383,1531,6143},{47,71,127,191,281,283,383,1531,6791},{47,71,127,191,281,283,383,1531,8191},{47,71,127,191,281,283,383,1531,4583,8191},{47,71,127,191,281,283,383,1531,6143,8191},{47,71,127,191,281,283,383,1531,6791,8191}] (by decide +kernel) ⟨hc1137,hc1138,hc1139,hc1140,hc1141,hc1142,hc1143,hc1144,True.intro⟩

theorem hc1146 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,3061}=true := by decide +kernel

theorem hc1147 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,3061,4583}=true := by decide +kernel

theorem hc1148 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,3061,6121}=true := by decide +kernel

theorem hc1149 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,3061,6143}=true := by decide +kernel

theorem hc1150 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,3061,6791}=true := by decide +kernel

theorem hc1151 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,3061,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
