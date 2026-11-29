import SeedBudget.SevenTableParts.Part0347

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3720 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391,6007,6781}=true := by decide +kernel

theorem hc3721 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391,6007,8191}=true := by decide +kernel

theorem hc3722 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391,6781,8191}=true := by decide +kernel

theorem hc3723 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391,6007,6781,8191}=true := by decide +kernel

theorem hc3724 : searchClosed 49 12 {47,53,127,191,383,751,761,1531,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,383,751,761,1531,3391}) [{47,53,127,191,383,751,761,1531,3391},{47,53,127,191,383,751,761,1531,3391,6007},{47,53,127,191,383,751,761,1531,3391,6781},{47,53,127,191,383,751,761,1531,3391,8191},{47,53,127,191,383,751,761,1531,3391,6007,6781},{47,53,127,191,383,751,761,1531,3391,6007,8191},{47,53,127,191,383,751,761,1531,3391,6781,8191},{47,53,127,191,383,751,761,1531,3391,6007,6781,8191}] (by decide +kernel) ⟨hc3716,hc3717,hc3718,hc3719,hc3720,hc3721,hc3722,hc3723,True.intro⟩

theorem hc3725 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,3391}=true := by decide +kernel

theorem hc3726 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,3391,6007}=true := by decide +kernel

theorem hc3727 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,3391,6121}=true := by decide +kernel

theorem hc3728 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,3391,6781}=true := by decide +kernel

theorem hc3729 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,3391,8191}=true := by decide +kernel

theorem hc3730 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,3391,6007,6121}=true := by decide +kernel

theorem hc3731 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,3391,6007,6781}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
