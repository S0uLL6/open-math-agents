import SeedBudget.SevenTableParts.Part0061

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1116 : searchClosed 50 11 {47,71,127,191,283,383,751,761,1531,1697}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,283,383,751,761,1531,1697}) [{47,71,127,191,283,383,751,761,1531,1697},{47,71,127,191,283,383,751,761,1531,1697,3061}] (by decide +kernel) ⟨hc1106,hc1115,True.intro⟩

theorem hc1117 : searchClosed 51 10 {47,71,127,191,283,383,751,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,383,751,761}) [{47,71,127,191,283,383,751,761},{47,71,127,191,283,383,751,761,1531},{47,71,127,191,283,383,751,761,1697},{47,71,127,191,283,383,751,761,1531,1697}] (by decide +kernel) ⟨hc1094,hc1104,hc1105,hc1116,True.intro⟩

theorem hc1118 : searchClosed 52 9 {47,71,127,191,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,283,383}) [{47,71,127,191,283,383},{47,71,127,191,283,383,563},{47,71,127,191,283,383,751},{47,71,127,191,283,383,761},{47,71,127,191,283,383,563,761},{47,71,127,191,283,383,751,761}] (by decide +kernel) ⟨hc1059,hc1070,hc1081,hc1086,hc1093,hc1117,True.intro⟩

theorem hc1119 : searchClosed 51 10 {47,71,127,191,283,431}=true := by decide +kernel

theorem hc1120 : searchClosed 51 10 {47,71,127,191,283,431,751}=true := by decide +kernel

theorem hc1121 : searchClosed 52 9 {47,71,127,191,283,431}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,283,431}) [{47,71,127,191,283,431},{47,71,127,191,283,431,751}] (by decide +kernel) ⟨hc1119,hc1120,True.intro⟩

theorem hc1122 : searchClosed 50 11 {47,71,127,191,281,283,383}=true := by decide +kernel

theorem hc1123 : searchClosed 48 13 {47,71,127,191,281,283,383,1123}=true := by decide +kernel

theorem hc1124 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,4583}=true := by decide +kernel

theorem hc1125 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,6143}=true := by decide +kernel

theorem hc1126 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,6737}=true := by decide +kernel

theorem hc1127 : searchClosed 48 13 {47,71,127,191,281,283,383,1123,6791}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
