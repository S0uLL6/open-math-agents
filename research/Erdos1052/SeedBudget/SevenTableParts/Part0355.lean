import SeedBudget.SevenTableParts.Part0354

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3804 : searchClosed 50 11 {47,53,127,211,1151}=true := by decide +kernel

theorem hc3805 : searchClosed 50 11 {47,53,127,211,1523}=true := by decide +kernel

theorem hc3806 : searchClosed 50 11 {47,53,127,211,1151,1523}=true := by decide +kernel

theorem hc3807 : searchClosed 51 10 {47,53,127,211}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211}) [{47,53,127,211},{47,53,127,211,1151},{47,53,127,211,1523},{47,53,127,211,1151,1523}] (by decide +kernel) ⟨hc3803,hc3804,hc3805,hc3806,True.intro⟩

theorem hc3808 : searchClosed 50 11 {47,53,127,211,563}=true := by decide +kernel

theorem hc3809 : searchClosed 50 11 {47,53,127,211,563,1151}=true := by decide +kernel

theorem hc3810 : searchClosed 50 11 {47,53,127,211,563,1523}=true := by decide +kernel

theorem hc3811 : searchClosed 51 10 {47,53,127,211,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,563}) [{47,53,127,211,563},{47,53,127,211,563,1151},{47,53,127,211,563,1523}] (by decide +kernel) ⟨hc3808,hc3809,hc3810,True.intro⟩

theorem hc3812 : searchClosed 50 11 {47,53,127,211,751}=true := by decide +kernel

theorem hc3813 : searchClosed 50 11 {47,53,127,211,751,1151}=true := by decide +kernel

theorem hc3814 : searchClosed 50 11 {47,53,127,211,751,1523}=true := by decide +kernel

theorem hc3815 : searchClosed 50 11 {47,53,127,211,751,1151,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
