import SeedBudget.SevenTableParts.Part0356

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3828 : searchClosed 50 11 {47,53,127,211,281,1123,1523}=true := by decide +kernel

theorem hc3829 : searchClosed 51 10 {47,53,127,211,281}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,281}) [{47,53,127,211,281},{47,53,127,211,281,1123},{47,53,127,211,281,1151},{47,53,127,211,281,1523},{47,53,127,211,281,1123,1151},{47,53,127,211,281,1123,1523}] (by decide +kernel) ⟨hc3823,hc3824,hc3825,hc3826,hc3827,hc3828,True.intro⟩

theorem hc3830 : searchClosed 50 11 {47,53,127,211,281,761}=true := by decide +kernel

theorem hc3831 : searchClosed 50 11 {47,53,127,211,281,761,1123}=true := by decide +kernel

theorem hc3832 : searchClosed 51 10 {47,53,127,211,281,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,281,761}) [{47,53,127,211,281,761},{47,53,127,211,281,761,1123}] (by decide +kernel) ⟨hc3830,hc3831,True.intro⟩

theorem hc3833 : searchClosed 52 9 {47,53,127,211,281}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,281}) [{47,53,127,211,281},{47,53,127,211,281,761}] (by decide +kernel) ⟨hc3829,hc3832,True.intro⟩

theorem hc3834 : searchClosed 50 11 {47,53,127,211,383}=true := by decide +kernel

theorem hc3835 : searchClosed 50 11 {47,53,127,211,383,1151}=true := by decide +kernel

theorem hc3836 : searchClosed 50 11 {47,53,127,211,383,1523}=true := by decide +kernel

theorem hc3837 : searchClosed 50 11 {47,53,127,211,383,1531}=true := by decide +kernel

theorem hc3838 : searchClosed 50 11 {47,53,127,211,383,1151,1531}=true := by decide +kernel

theorem hc3839 : searchClosed 50 11 {47,53,127,211,383,1523,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
