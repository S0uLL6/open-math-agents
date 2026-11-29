import SeedBudget.SevenTableParts.Part0047

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc948 : searchClosed 50 11 {47,71,127,191,283,1697}=true := by decide +kernel

theorem hc949 : searchClosed 50 11 {47,71,127,191,283,1151,1523}=true := by decide +kernel

theorem hc950 : searchClosed 50 11 {47,71,127,191,283,1151,1697}=true := by decide +kernel

theorem hc951 : searchClosed 50 11 {47,71,127,191,283,1523,1697}=true := by decide +kernel

theorem hc952 : searchClosed 51 10 {47,71,127,191,283}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283}) [{47,71,127,191,283},{47,71,127,191,283,1151},{47,71,127,191,283,1523},{47,71,127,191,283,1697},{47,71,127,191,283,1151,1523},{47,71,127,191,283,1151,1697},{47,71,127,191,283,1523,1697}] (by decide +kernel) ⟨hc945,hc946,hc947,hc948,hc949,hc950,hc951,True.intro⟩

theorem hc953 : searchClosed 50 11 {47,71,127,191,283,563}=true := by decide +kernel

theorem hc954 : searchClosed 50 11 {47,71,127,191,283,563,1151}=true := by decide +kernel

theorem hc955 : searchClosed 50 11 {47,71,127,191,283,563,1523}=true := by decide +kernel

theorem hc956 : searchClosed 50 11 {47,71,127,191,283,563,1697}=true := by decide +kernel

theorem hc957 : searchClosed 50 11 {47,71,127,191,283,563,1523,1697}=true := by decide +kernel

theorem hc958 : searchClosed 51 10 {47,71,127,191,283,563}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,563}) [{47,71,127,191,283,563},{47,71,127,191,283,563,1151},{47,71,127,191,283,563,1523},{47,71,127,191,283,563,1697},{47,71,127,191,283,563,1523,1697}] (by decide +kernel) ⟨hc953,hc954,hc955,hc956,hc957,True.intro⟩

theorem hc959 : searchClosed 50 11 {47,71,127,191,283,751}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
