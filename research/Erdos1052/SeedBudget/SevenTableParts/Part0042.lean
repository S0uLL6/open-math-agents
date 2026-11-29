import SeedBudget.SevenTableParts.Part0041

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc876 : searchClosed 50 11 {47,71,127,281,283,383,1151}=true := by decide +kernel

theorem hc877 : searchClosed 50 11 {47,71,127,281,283,383,1523}=true := by decide +kernel

theorem hc878 : searchClosed 50 11 {47,71,127,281,283,383,1531}=true := by decide +kernel

theorem hc879 : searchClosed 50 11 {47,71,127,281,283,383,1697}=true := by decide +kernel

theorem hc880 : searchClosed 50 11 {47,71,127,281,283,383,1123,1151}=true := by decide +kernel

theorem hc881 : searchClosed 50 11 {47,71,127,281,283,383,1123,1523}=true := by decide +kernel

theorem hc882 : searchClosed 50 11 {47,71,127,281,283,383,1123,1531}=true := by decide +kernel

theorem hc883 : searchClosed 50 11 {47,71,127,281,283,383,1123,1697}=true := by decide +kernel

theorem hc884 : searchClosed 50 11 {47,71,127,281,283,383,1151,1531}=true := by decide +kernel

theorem hc885 : searchClosed 50 11 {47,71,127,281,283,383,1523,1531}=true := by decide +kernel

theorem hc886 : searchClosed 50 11 {47,71,127,281,283,383,1523,1697}=true := by decide +kernel

theorem hc887 : searchClosed 50 11 {47,71,127,281,283,383,1531,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
