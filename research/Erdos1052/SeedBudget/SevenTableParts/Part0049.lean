import SeedBudget.SevenTableParts.Part0048

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc960 : searchClosed 50 11 {47,71,127,191,283,751,1151}=true := by decide +kernel

theorem hc961 : searchClosed 50 11 {47,71,127,191,283,751,1523}=true := by decide +kernel

theorem hc962 : searchClosed 50 11 {47,71,127,191,283,751,1697}=true := by decide +kernel

theorem hc963 : searchClosed 50 11 {47,71,127,191,283,751,1151,1523}=true := by decide +kernel

theorem hc964 : searchClosed 50 11 {47,71,127,191,283,751,1151,1697}=true := by decide +kernel

theorem hc965 : searchClosed 50 11 {47,71,127,191,283,751,1523,1697}=true := by decide +kernel

theorem hc966 : searchClosed 51 10 {47,71,127,191,283,751}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,283,751}) [{47,71,127,191,283,751},{47,71,127,191,283,751,1151},{47,71,127,191,283,751,1523},{47,71,127,191,283,751,1697},{47,71,127,191,283,751,1151,1523},{47,71,127,191,283,751,1151,1697},{47,71,127,191,283,751,1523,1697}] (by decide +kernel) ⟨hc959,hc960,hc961,hc962,hc963,hc964,hc965,True.intro⟩

theorem hc967 : searchClosed 51 10 {47,71,127,191,283,761}=true := by decide +kernel

theorem hc968 : searchClosed 51 10 {47,71,127,191,283,863}=true := by decide +kernel

theorem hc969 : searchClosed 51 10 {47,71,127,191,283,563,761}=true := by decide +kernel

theorem hc970 : searchClosed 51 10 {47,71,127,191,283,751,761}=true := by decide +kernel

theorem hc971 : searchClosed 51 10 {47,71,127,191,283,751,863}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
