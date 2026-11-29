import SeedBudget.SevenTableParts.Part0423

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4812 : searchClosed 50 11 {47,53,127,191,211,563,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,563,1523}) [{47,53,127,191,211,563,1523},{47,53,127,191,211,563,1523,2251}] (by decide +kernel) ⟨hc4810,hc4811,True.intro⟩

theorem hc4813 : searchClosed 51 10 {47,53,127,191,211,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,563}) [{47,53,127,191,211,563},{47,53,127,191,211,563,1523}] (by decide +kernel) ⟨hc4809,hc4812,True.intro⟩

theorem hc4814 : searchClosed 48 13 {47,53,127,191,211,751}=true := by decide +kernel

theorem hc4815 : searchClosed 48 13 {47,53,127,191,211,751,4583}=true := by decide +kernel

theorem hc4816 : searchClosed 48 13 {47,53,127,191,211,751,6007}=true := by decide +kernel

theorem hc4817 : searchClosed 48 13 {47,53,127,191,211,751,6143}=true := by decide +kernel

theorem hc4818 : searchClosed 48 13 {47,53,127,191,211,751,8191}=true := by decide +kernel

theorem hc4819 : searchClosed 48 13 {47,53,127,191,211,751,4583,6007}=true := by decide +kernel

theorem hc4820 : searchClosed 48 13 {47,53,127,191,211,751,4583,6143}=true := by decide +kernel

theorem hc4821 : searchClosed 48 13 {47,53,127,191,211,751,4583,8191}=true := by decide +kernel

theorem hc4822 : searchClosed 48 13 {47,53,127,191,211,751,6007,6143}=true := by decide +kernel

theorem hc4823 : searchClosed 48 13 {47,53,127,191,211,751,6007,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
