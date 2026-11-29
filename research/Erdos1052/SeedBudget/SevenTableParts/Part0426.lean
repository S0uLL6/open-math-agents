import SeedBudget.SevenTableParts.Part0425

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4848 : searchClosed 48 13 {47,53,127,191,211,751,1151,6007}=true := by decide +kernel

theorem hc4849 : searchClosed 48 13 {47,53,127,191,211,751,1151,8191}=true := by decide +kernel

theorem hc4850 : searchClosed 48 13 {47,53,127,191,211,751,1151,4603,6007}=true := by decide +kernel

theorem hc4851 : searchClosed 48 13 {47,53,127,191,211,751,1151,4603,8191}=true := by decide +kernel

theorem hc4852 : searchClosed 48 13 {47,53,127,191,211,751,1151,6007,8191}=true := by decide +kernel

theorem hc4853 : searchClosed 48 13 {47,53,127,191,211,751,1151,4603,6007,8191}=true := by decide +kernel

theorem hc4854 : searchClosed 49 12 {47,53,127,191,211,751,1151}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,751,1151}) [{47,53,127,191,211,751,1151},{47,53,127,191,211,751,1151,4603},{47,53,127,191,211,751,1151,6007},{47,53,127,191,211,751,1151,8191},{47,53,127,191,211,751,1151,4603,6007},{47,53,127,191,211,751,1151,4603,8191},{47,53,127,191,211,751,1151,6007,8191},{47,53,127,191,211,751,1151,4603,6007,8191}] (by decide +kernel) ⟨hc4846,hc4847,hc4848,hc4849,hc4850,hc4851,hc4852,hc4853,True.intro⟩

theorem hc4855 : searchClosed 50 11 {47,53,127,191,211,751,1151}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,751,1151}) [{47,53,127,191,211,751,1151}] (by decide +kernel) ⟨hc4854,True.intro⟩

theorem hc4856 : searchClosed 48 13 {47,53,127,191,211,751,1523}=true := by decide +kernel

theorem hc4857 : searchClosed 48 13 {47,53,127,191,211,751,1523,4583}=true := by decide +kernel

theorem hc4858 : searchClosed 48 13 {47,53,127,191,211,751,1523,6007}=true := by decide +kernel

theorem hc4859 : searchClosed 48 13 {47,53,127,191,211,751,1523,6091}=true := by decide +kernel

theorem hc4860 : searchClosed 48 13 {47,53,127,191,211,751,1523,6143}=true := by decide +kernel

theorem hc4861 : searchClosed 48 13 {47,53,127,191,211,751,1523,8191}=true := by decide +kernel

theorem hc4862 : searchClosed 48 13 {47,53,127,191,211,751,1523,4583,6007}=true := by decide +kernel

theorem hc4863 : searchClosed 48 13 {47,53,127,191,211,751,1523,4583,6091}=true := by decide +kernel

theorem hc4864 : searchClosed 48 13 {47,53,127,191,211,751,1523,4583,8191}=true := by decide +kernel

theorem hc4865 : searchClosed 48 13 {47,53,127,191,211,751,1523,6007,6091}=true := by decide +kernel

theorem hc4866 : searchClosed 48 13 {47,53,127,191,211,751,1523,6007,6143}=true := by decide +kernel

theorem hc4867 : searchClosed 48 13 {47,53,127,191,211,751,1523,6007,8191}=true := by decide +kernel

theorem hc4868 : searchClosed 48 13 {47,53,127,191,211,751,1523,6091,6143}=true := by decide +kernel

theorem hc4869 : searchClosed 48 13 {47,53,127,191,211,751,1523,6091,8191}=true := by decide +kernel

theorem hc4870 : searchClosed 48 13 {47,53,127,191,211,751,1523,6143,8191}=true := by decide +kernel

theorem hc4871 : searchClosed 48 13 {47,53,127,191,211,751,1523,4583,6007,6091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
