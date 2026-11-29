import SeedBudget.SevenTableParts.Part0421

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4788 : searchClosed 53 8 {47,53,127,211}=true := close_split (k:=52) (L:=8) (P:={47,53,127,211}) [{47,53,127,211},{47,53,127,211,281},{47,53,127,211,383},{47,53,127,211,421},{47,53,127,211,431},{47,53,127,211,281,383},{47,53,127,211,281,421},{47,53,127,211,383,421},{47,53,127,211,421,431},{47,53,127,211,281,383,421}] (by decide +kernel) ⟨hc3822,hc3833,hc3964,hc3988,hc3991,hc4071,hc4152,hc4621,hc4626,hc4787,True.intro⟩

theorem hc4789 : searchClosed 50 11 {47,53,127,191,211}=true := by decide +kernel

theorem hc4790 : searchClosed 50 11 {47,53,127,191,211,1151}=true := by decide +kernel

theorem hc4791 : searchClosed 48 13 {47,53,127,191,211,1523,4583}=true := by decide +kernel

theorem hc4792 : searchClosed 48 13 {47,53,127,191,211,1523,6091}=true := by decide +kernel

theorem hc4793 : searchClosed 48 13 {47,53,127,191,211,1523,6143}=true := by decide +kernel

theorem hc4794 : searchClosed 48 13 {47,53,127,191,211,1523,4583,6091}=true := by decide +kernel

theorem hc4795 : searchClosed 48 13 {47,53,127,191,211,1523,4583,8191}=true := by decide +kernel

theorem hc4796 : searchClosed 48 13 {47,53,127,191,211,1523,6091,6143}=true := by decide +kernel

theorem hc4797 : searchClosed 48 13 {47,53,127,191,211,1523,6091,8191}=true := by decide +kernel

theorem hc4798 : searchClosed 48 13 {47,53,127,191,211,1523,6143,8191}=true := by decide +kernel

theorem hc4799 : searchClosed 48 13 {47,53,127,191,211,1523,4583,6091,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
