import SeedBudget.SevenTableParts.Part0355

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3816 : searchClosed 51 10 {47,53,127,211,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,751}) [{47,53,127,211,751},{47,53,127,211,751,1151},{47,53,127,211,751,1523},{47,53,127,211,751,1151,1523}] (by decide +kernel) ⟨hc3812,hc3813,hc3814,hc3815,True.intro⟩

theorem hc3817 : searchClosed 51 10 {47,53,127,211,761}=true := by decide +kernel

theorem hc3818 : searchClosed 51 10 {47,53,127,211,863}=true := by decide +kernel

theorem hc3819 : searchClosed 51 10 {47,53,127,211,563,761}=true := by decide +kernel

theorem hc3820 : searchClosed 51 10 {47,53,127,211,751,761}=true := by decide +kernel

theorem hc3821 : searchClosed 51 10 {47,53,127,211,751,863}=true := by decide +kernel

theorem hc3822 : searchClosed 52 9 {47,53,127,211}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211}) [{47,53,127,211},{47,53,127,211,563},{47,53,127,211,751},{47,53,127,211,761},{47,53,127,211,863},{47,53,127,211,563,761},{47,53,127,211,751,761},{47,53,127,211,751,863}] (by decide +kernel) ⟨hc3807,hc3811,hc3816,hc3817,hc3818,hc3819,hc3820,hc3821,True.intro⟩

theorem hc3823 : searchClosed 50 11 {47,53,127,211,281}=true := by decide +kernel

theorem hc3824 : searchClosed 50 11 {47,53,127,211,281,1123}=true := by decide +kernel

theorem hc3825 : searchClosed 50 11 {47,53,127,211,281,1151}=true := by decide +kernel

theorem hc3826 : searchClosed 50 11 {47,53,127,211,281,1523}=true := by decide +kernel

theorem hc3827 : searchClosed 50 11 {47,53,127,211,281,1123,1151}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
