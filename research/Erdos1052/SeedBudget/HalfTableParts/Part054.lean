import SeedBudget.HalfTableParts.Part053

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1128 : searchClosed 22 11 {47,53,127,211,281,383}=true := by decide +kernel

theorem hc1129 : searchClosed 22 11 {47,53,127,211,281,383,1123}=true := by decide +kernel

theorem hc1130 : searchClosed 21 12 {47,53,127,211,281,383,1531}=true := by decide +kernel

theorem hc1131 : searchClosed 21 12 {47,53,127,211,281,383,1531,3061}=true := by decide +kernel

theorem hc1132 : searchClosed 22 11 {47,53,127,211,281,383,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,281,383,1531}) [{47,53,127,211,281,383,1531},{47,53,127,211,281,383,1531,3061}] (by decide +kernel) ⟨hc1130,hc1131,True.intro⟩

theorem hc1133 : searchClosed 21 12 {47,53,127,211,281,383,1123,1531}=true := by decide +kernel

theorem hc1134 : searchClosed 21 12 {47,53,127,211,281,383,1123,1531,3061}=true := by decide +kernel

theorem hc1135 : searchClosed 22 11 {47,53,127,211,281,383,1123,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,281,383,1123,1531}) [{47,53,127,211,281,383,1123,1531},{47,53,127,211,281,383,1123,1531,3061}] (by decide +kernel) ⟨hc1133,hc1134,True.intro⟩

theorem hc1136 : searchClosed 23 10 {47,53,127,211,281,383}=true := close_split (k:=22) (L:=10) (P:={47,53,127,211,281,383}) [{47,53,127,211,281,383},{47,53,127,211,281,383,1123},{47,53,127,211,281,383,1531},{47,53,127,211,281,383,1123,1531}] (by decide +kernel) ⟨hc1128,hc1129,hc1132,hc1135,True.intro⟩

theorem hc1137 : searchClosed 24 9 {47,53,127,211,281,383}=true := close_split (k:=23) (L:=9) (P:={47,53,127,211,281,383}) [{47,53,127,211,281,383}] (by decide +kernel) ⟨hc1136,True.intro⟩

theorem hc1138 : searchClosed 21 12 {47,53,127,211,281,421}=true := by decide +kernel

theorem hc1139 : searchClosed 21 12 {47,53,127,211,281,421,3371}=true := by decide +kernel

theorem hc1140 : searchClosed 22 11 {47,53,127,211,281,421}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,281,421}) [{47,53,127,211,281,421},{47,53,127,211,281,421,3371}] (by decide +kernel) ⟨hc1138,hc1139,True.intro⟩

theorem hc1141 : searchClosed 20 13 {47,53,127,211,281,421,1123}=true := by decide +kernel

theorem hc1142 : searchClosed 20 13 {47,53,127,211,281,421,1123,5051}=true := by decide +kernel

theorem hc1143 : searchClosed 20 13 {47,53,127,211,281,421,1123,6143}=true := by decide +kernel

theorem hc1144 : searchClosed 20 13 {47,53,127,211,281,421,1123,6737}=true := by decide +kernel

theorem hc1145 : searchClosed 20 13 {47,53,127,211,281,421,1123,8191}=true := by decide +kernel

theorem hc1146 : searchClosed 20 13 {47,53,127,211,281,421,1123,5051,8191}=true := by decide +kernel

theorem hc1147 : searchClosed 20 13 {47,53,127,211,281,421,1123,6143,8191}=true := by decide +kernel

theorem hc1148 : searchClosed 20 13 {47,53,127,211,281,421,1123,6737,8191}=true := by decide +kernel

theorem hc1149 : searchClosed 21 12 {47,53,127,211,281,421,1123}=true := close_split (k:=20) (L:=12) (P:={47,53,127,211,281,421,1123}) [{47,53,127,211,281,421,1123},{47,53,127,211,281,421,1123,5051},{47,53,127,211,281,421,1123,6143},{47,53,127,211,281,421,1123,6737},{47,53,127,211,281,421,1123,8191},{47,53,127,211,281,421,1123,5051,8191},{47,53,127,211,281,421,1123,6143,8191},{47,53,127,211,281,421,1123,6737,8191}] (by decide +kernel) ⟨hc1141,hc1142,hc1143,hc1144,hc1145,hc1146,hc1147,hc1148,True.intro⟩

theorem hc1150 : searchClosed 22 11 {47,53,127,211,281,421,1123}=true := close_split (k:=21) (L:=11) (P:={47,53,127,211,281,421,1123}) [{47,53,127,211,281,421,1123}] (by decide +kernel) ⟨hc1149,True.intro⟩

theorem hc1151 : searchClosed 22 11 {47,53,127,211,281,421,1523}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
