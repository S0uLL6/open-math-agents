import SeedBudget.SevenTableParts.Part0062

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1128 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,8191}=true := by decide +kernel

theorem hc1129 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,4583,8191}=true := by decide +kernel

theorem hc1130 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,6143,8191}=true := by decide +kernel

theorem hc1131 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,6737,8191}=true := by decide +kernel

theorem hc1132 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,6791,8191}=true := by decide +kernel

theorem hc1133 : searchClosed 49 12 {47,71,127,191,281,283,383,1123}=true := close_split (k:=48) (L:=12) (P:={47,71,127,191,281,283,383,1123}) [{47,71,127,191,281,283,383,1123},{47,71,127,191,281,283,383,1123,4583},{47,71,127,191,281,283,383,1123,6143},{47,71,127,191,281,283,383,1123,6737},{47,71,127,191,281,283,383,1123,6791},{47,71,127,191,281,283,383,1123,8191},{47,71,127,191,281,283,383,1123,4583,8191},{47,71,127,191,281,283,383,1123,6143,8191},{47,71,127,191,281,283,383,1123,6737,8191},{47,71,127,191,281,283,383,1123,6791,8191}] (by decide +kernel) ⟨hc1123,hc1124,hc1125,hc1126,hc1127,hc1128,hc1129,hc1130,hc1131,hc1132,True.intro⟩

theorem hc1134 : searchClosed 49 12 {47,71,127,191,281,283,383,1123,2297}=true := by decide +kernel

theorem hc1135 : searchClosed 50 11 {47,71,127,191,281,283,383,1123}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,281,283,383,1123}) [{47,71,127,191,281,283,383,1123},{47,71,127,191,281,283,383,1123,2297}] (by decide +kernel) ⟨hc1133,hc1134,True.intro⟩

theorem hc1136 : searchClosed 50 11 {47,71,127,191,281,283,383,1523}=true := by decide +kernel

theorem hc1137 : searchClosed 48 13 {47,71,127,191,281,283,383,1531}=true := by decide +kernel

theorem hc1138 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,4583}=true := by decide +kernel

theorem hc1139 : searchClosed 48 13 {47,71,127,191,281,283,383,1531,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
