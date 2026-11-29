import SeedBudget.SevenTableParts.Part0053

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1020 : searchClosed 50 11 {47,71,127,191,281,283,1523}=true := by decide +kernel

theorem hc1021 : searchClosed 50 11 {47,71,127,191,281,283,1697}=true := by decide +kernel

theorem hc1022 : searchClosed 50 11 {47,71,127,191,281,283,1123,1151}=true := by decide +kernel

theorem hc1023 : searchClosed 50 11 {47,71,127,191,281,283,1123,1523}=true := by decide +kernel

theorem hc1024 : searchClosed 50 11 {47,71,127,191,281,283,1123,1697}=true := by decide +kernel

theorem hc1025 : searchClosed 50 11 {47,71,127,191,281,283,1523,1697}=true := by decide +kernel

theorem hc1026 : searchClosed 50 11 {47,71,127,191,281,283,1123,1523,1697}=true := by decide +kernel

theorem hc1027 : searchClosed 51 10 {47,71,127,191,281,283}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,281,283}) [{47,71,127,191,281,283},{47,71,127,191,281,283,1123},{47,71,127,191,281,283,1151},{47,71,127,191,281,283,1523},{47,71,127,191,281,283,1697},{47,71,127,191,281,283,1123,1151},{47,71,127,191,281,283,1123,1523},{47,71,127,191,281,283,1123,1697},{47,71,127,191,281,283,1523,1697},{47,71,127,191,281,283,1123,1523,1697}] (by decide +kernel) ⟨hc1017,hc1018,hc1019,hc1020,hc1021,hc1022,hc1023,hc1024,hc1025,hc1026,True.intro⟩

theorem hc1028 : searchClosed 50 11 {47,71,127,191,281,283,761}=true := by decide +kernel

theorem hc1029 : searchClosed 50 11 {47,71,127,191,281,283,761,1123}=true := by decide +kernel

theorem hc1030 : searchClosed 50 11 {47,71,127,191,281,283,761,1697}=true := by decide +kernel

theorem hc1031 : searchClosed 50 11 {47,71,127,191,281,283,761,1123,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
