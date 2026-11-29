import SeedBudget.SevenTableParts.Part0346

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3696 : searchClosed 48 13 {47,53,127,191,383,751,761,3391}=true := by decide +kernel

theorem hc3697 : searchClosed 48 13 {47,53,127,191,383,751,761,3391,6007}=true := by decide +kernel

theorem hc3698 : searchClosed 48 13 {47,53,127,191,383,751,761,3391,6781}=true := by decide +kernel

theorem hc3699 : searchClosed 48 13 {47,53,127,191,383,751,761,3391,8191}=true := by decide +kernel

theorem hc3700 : searchClosed 48 13 {47,53,127,191,383,751,761,3391,6007,6781}=true := by decide +kernel

theorem hc3701 : searchClosed 48 13 {47,53,127,191,383,751,761,3391,6007,8191}=true := by decide +kernel

theorem hc3702 : searchClosed 48 13 {47,53,127,191,383,751,761,3391,6781,8191}=true := by decide +kernel

theorem hc3703 : searchClosed 48 13 {47,53,127,191,383,751,761,3391,6007,6781,8191}=true := by decide +kernel

theorem hc3704 : searchClosed 49 12 {47,53,127,191,383,751,761,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,383,751,761,3391}) [{47,53,127,191,383,751,761,3391},{47,53,127,191,383,751,761,3391,6007},{47,53,127,191,383,751,761,3391,6781},{47,53,127,191,383,751,761,3391,8191},{47,53,127,191,383,751,761,3391,6007,6781},{47,53,127,191,383,751,761,3391,6007,8191},{47,53,127,191,383,751,761,3391,6781,8191},{47,53,127,191,383,751,761,3391,6007,6781,8191}] (by decide +kernel) ⟨hc3696,hc3697,hc3698,hc3699,hc3700,hc3701,hc3702,hc3703,True.intro⟩

theorem hc3705 : searchClosed 50 11 {47,53,127,191,383,751,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,383,751,761}) [{47,53,127,191,383,751,761},{47,53,127,191,383,751,761,3391}] (by decide +kernel) ⟨hc3695,hc3704,True.intro⟩

theorem hc3706 : searchClosed 49 12 {47,53,127,191,383,751,761,1531}=true := by decide +kernel

theorem hc3707 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061}=true := by decide +kernel

theorem hc3708 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,6007}=true := by decide +kernel

theorem hc3709 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,6121}=true := by decide +kernel

theorem hc3710 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,8191}=true := by decide +kernel

theorem hc3711 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,6007,6121}=true := by decide +kernel

theorem hc3712 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,6007,8191}=true := by decide +kernel

theorem hc3713 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,6121,8191}=true := by decide +kernel

theorem hc3714 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc3715 : searchClosed 49 12 {47,53,127,191,383,751,761,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,383,751,761,1531,3061}) [{47,53,127,191,383,751,761,1531,3061},{47,53,127,191,383,751,761,1531,3061,6007},{47,53,127,191,383,751,761,1531,3061,6121},{47,53,127,191,383,751,761,1531,3061,8191},{47,53,127,191,383,751,761,1531,3061,6007,6121},{47,53,127,191,383,751,761,1531,3061,6007,8191},{47,53,127,191,383,751,761,1531,3061,6121,8191},{47,53,127,191,383,751,761,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc3707,hc3708,hc3709,hc3710,hc3711,hc3712,hc3713,hc3714,True.intro⟩

theorem hc3716 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391}=true := by decide +kernel

theorem hc3717 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391,6007}=true := by decide +kernel

theorem hc3718 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391,6781}=true := by decide +kernel

theorem hc3719 : searchClosed 48 13 {47,53,127,191,383,751,761,1531,3391,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
