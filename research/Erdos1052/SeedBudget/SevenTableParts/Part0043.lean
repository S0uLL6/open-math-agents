import SeedBudget.SevenTableParts.Part0042

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc888 : searchClosed 50 11 {47,71,127,281,283,383,1123,1151,1531}=true := by decide +kernel

theorem hc889 : searchClosed 50 11 {47,71,127,281,283,383,1123,1523,1531}=true := by decide +kernel

theorem hc890 : searchClosed 50 11 {47,71,127,281,283,383,1123,1523,1697}=true := by decide +kernel

theorem hc891 : searchClosed 50 11 {47,71,127,281,283,383,1123,1531,1697}=true := by decide +kernel

theorem hc892 : searchClosed 50 11 {47,71,127,281,283,383,1523,1531,1697}=true := by decide +kernel

theorem hc893 : searchClosed 50 11 {47,71,127,281,283,383,1123,1523,1531,1697}=true := by decide +kernel

theorem hc894 : searchClosed 51 10 {47,71,127,281,283,383}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281,283,383}) [{47,71,127,281,283,383},{47,71,127,281,283,383,1123},{47,71,127,281,283,383,1151},{47,71,127,281,283,383,1523},{47,71,127,281,283,383,1531},{47,71,127,281,283,383,1697},{47,71,127,281,283,383,1123,1151},{47,71,127,281,283,383,1123,1523},{47,71,127,281,283,383,1123,1531},{47,71,127,281,283,383,1123,1697},{47,71,127,281,283,383,1151,1531},{47,71,127,281,283,383,1523,1531},{47,71,127,281,283,383,1523,1697},{47,71,127,281,283,383,1531,1697},{47,71,127,281,283,383,1123,1151,1531},{47,71,127,281,283,383,1123,1523,1531},{47,71,127,281,283,383,1123,1523,1697},{47,71,127,281,283,383,1123,1531,1697},{47,71,127,281,283,383,1523,1531,1697},{47,71,127,281,283,383,1123,1523,1531,1697}] (by decide +kernel) ⟨hc874,hc875,hc876,hc877,hc878,hc879,hc880,hc881,hc882,hc883,hc884,hc885,hc886,hc887,hc888,hc889,hc890,hc891,hc892,hc893,True.intro⟩

theorem hc895 : searchClosed 50 11 {47,71,127,281,283,383,761}=true := by decide +kernel

theorem hc896 : searchClosed 50 11 {47,71,127,281,283,383,761,1123}=true := by decide +kernel

theorem hc897 : searchClosed 50 11 {47,71,127,281,283,383,761,1531}=true := by decide +kernel

theorem hc898 : searchClosed 50 11 {47,71,127,281,283,383,761,1697}=true := by decide +kernel

theorem hc899 : searchClosed 50 11 {47,71,127,281,283,383,761,1123,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
