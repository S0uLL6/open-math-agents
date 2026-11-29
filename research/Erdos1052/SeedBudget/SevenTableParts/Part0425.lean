import SeedBudget.SevenTableParts.Part0424

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4824 : searchClosed 48 13 {47,53,127,191,211,751,6143,8191}=true := by decide +kernel

theorem hc4825 : searchClosed 48 13 {47,53,127,191,211,751,4583,6007,6143}=true := by decide +kernel

theorem hc4826 : searchClosed 48 13 {47,53,127,191,211,751,4583,6007,8191}=true := by decide +kernel

theorem hc4827 : searchClosed 48 13 {47,53,127,191,211,751,4583,6143,8191}=true := by decide +kernel

theorem hc4828 : searchClosed 48 13 {47,53,127,191,211,751,6007,6143,8191}=true := by decide +kernel

theorem hc4829 : searchClosed 48 13 {47,53,127,191,211,751,4583,6007,6143,8191}=true := by decide +kernel

theorem hc4830 : searchClosed 49 12 {47,53,127,191,211,751}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,751}) [{47,53,127,191,211,751},{47,53,127,191,211,751,4583},{47,53,127,191,211,751,6007},{47,53,127,191,211,751,6143},{47,53,127,191,211,751,8191},{47,53,127,191,211,751,4583,6007},{47,53,127,191,211,751,4583,6143},{47,53,127,191,211,751,4583,8191},{47,53,127,191,211,751,6007,6143},{47,53,127,191,211,751,6007,8191},{47,53,127,191,211,751,6143,8191},{47,53,127,191,211,751,4583,6007,6143},{47,53,127,191,211,751,4583,6007,8191},{47,53,127,191,211,751,4583,6143,8191},{47,53,127,191,211,751,6007,6143,8191},{47,53,127,191,211,751,4583,6007,6143,8191}] (by decide +kernel) ⟨hc4814,hc4815,hc4816,hc4817,hc4818,hc4819,hc4820,hc4821,hc4822,hc4823,hc4824,hc4825,hc4826,hc4827,hc4828,hc4829,True.intro⟩

theorem hc4831 : searchClosed 48 13 {47,53,127,191,211,751,2531}=true := by decide +kernel

theorem hc4832 : searchClosed 48 13 {47,53,127,191,211,751,2531,4583}=true := by decide +kernel

theorem hc4833 : searchClosed 48 13 {47,53,127,191,211,751,2531,6007}=true := by decide +kernel

theorem hc4834 : searchClosed 48 13 {47,53,127,191,211,751,2531,6143}=true := by decide +kernel

theorem hc4835 : searchClosed 48 13 {47,53,127,191,211,751,2531,8191}=true := by decide +kernel

theorem hc4836 : searchClosed 48 13 {47,53,127,191,211,751,2531,4583,6007}=true := by decide +kernel

theorem hc4837 : searchClosed 48 13 {47,53,127,191,211,751,2531,4583,8191}=true := by decide +kernel

theorem hc4838 : searchClosed 48 13 {47,53,127,191,211,751,2531,6007,6143}=true := by decide +kernel

theorem hc4839 : searchClosed 48 13 {47,53,127,191,211,751,2531,6007,8191}=true := by decide +kernel

theorem hc4840 : searchClosed 48 13 {47,53,127,191,211,751,2531,6143,8191}=true := by decide +kernel

theorem hc4841 : searchClosed 48 13 {47,53,127,191,211,751,2531,4583,6007,8191}=true := by decide +kernel

theorem hc4842 : searchClosed 48 13 {47,53,127,191,211,751,2531,6007,6143,8191}=true := by decide +kernel

theorem hc4843 : searchClosed 49 12 {47,53,127,191,211,751,2531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,751,2531}) [{47,53,127,191,211,751,2531},{47,53,127,191,211,751,2531,4583},{47,53,127,191,211,751,2531,6007},{47,53,127,191,211,751,2531,6143},{47,53,127,191,211,751,2531,8191},{47,53,127,191,211,751,2531,4583,6007},{47,53,127,191,211,751,2531,4583,8191},{47,53,127,191,211,751,2531,6007,6143},{47,53,127,191,211,751,2531,6007,8191},{47,53,127,191,211,751,2531,6143,8191},{47,53,127,191,211,751,2531,4583,6007,8191},{47,53,127,191,211,751,2531,6007,6143,8191}] (by decide +kernel) ⟨hc4831,hc4832,hc4833,hc4834,hc4835,hc4836,hc4837,hc4838,hc4839,hc4840,hc4841,hc4842,True.intro⟩

theorem hc4844 : searchClosed 49 12 {47,53,127,191,211,751,3797}=true := by decide +kernel

theorem hc4845 : searchClosed 50 11 {47,53,127,191,211,751}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,751}) [{47,53,127,191,211,751},{47,53,127,191,211,751,2531},{47,53,127,191,211,751,3797}] (by decide +kernel) ⟨hc4830,hc4843,hc4844,True.intro⟩

theorem hc4846 : searchClosed 48 13 {47,53,127,191,211,751,1151}=true := by decide +kernel

theorem hc4847 : searchClosed 48 13 {47,53,127,191,211,751,1151,4603}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
