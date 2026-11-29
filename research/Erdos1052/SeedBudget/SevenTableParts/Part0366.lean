import SeedBudget.SevenTableParts.Part0365

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3960 : searchClosed 48 13 {47,53,127,211,383,751,761,1531,2531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc3961 : searchClosed 49 12 {47,53,127,211,383,751,761,1531,2531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,751,761,1531,2531,3061}) [{47,53,127,211,383,751,761,1531,2531,3061},{47,53,127,211,383,751,761,1531,2531,3061,6007},{47,53,127,211,383,751,761,1531,2531,3061,6121},{47,53,127,211,383,751,761,1531,2531,3061,8191},{47,53,127,211,383,751,761,1531,2531,3061,6007,6121},{47,53,127,211,383,751,761,1531,2531,3061,6007,8191},{47,53,127,211,383,751,761,1531,2531,3061,6121,8191},{47,53,127,211,383,751,761,1531,2531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc3953,hc3954,hc3955,hc3956,hc3957,hc3958,hc3959,hc3960,True.intro⟩

theorem hc3962 : searchClosed 50 11 {47,53,127,211,383,751,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,751,761,1531}) [{47,53,127,211,383,751,761,1531},{47,53,127,211,383,751,761,1531,2531},{47,53,127,211,383,751,761,1531,3061},{47,53,127,211,383,751,761,1531,2531,3061}] (by decide +kernel) ⟨hc3934,hc3935,hc3952,hc3961,True.intro⟩

theorem hc3963 : searchClosed 51 10 {47,53,127,211,383,751,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383,751,761}) [{47,53,127,211,383,751,761},{47,53,127,211,383,751,761,1531}] (by decide +kernel) ⟨hc3933,hc3962,True.intro⟩

theorem hc3964 : searchClosed 52 9 {47,53,127,211,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,383}) [{47,53,127,211,383},{47,53,127,211,383,563},{47,53,127,211,383,751},{47,53,127,211,383,761},{47,53,127,211,383,563,761},{47,53,127,211,383,751,761}] (by decide +kernel) ⟨hc3840,hc3872,hc3922,hc3925,hc3932,hc3963,True.intro⟩

theorem hc3965 : searchClosed 50 11 {47,53,127,211,421}=true := by decide +kernel

theorem hc3966 : searchClosed 50 11 {47,53,127,211,421,1151}=true := by decide +kernel

theorem hc3967 : searchClosed 50 11 {47,53,127,211,421,1523}=true := by decide +kernel

theorem hc3968 : searchClosed 50 11 {47,53,127,211,421,1151,1523}=true := by decide +kernel

theorem hc3969 : searchClosed 51 10 {47,53,127,211,421}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,421}) [{47,53,127,211,421},{47,53,127,211,421,1151},{47,53,127,211,421,1523},{47,53,127,211,421,1151,1523}] (by decide +kernel) ⟨hc3965,hc3966,hc3967,hc3968,True.intro⟩

theorem hc3970 : searchClosed 50 11 {47,53,127,211,421,563}=true := by decide +kernel

theorem hc3971 : searchClosed 50 11 {47,53,127,211,421,563,1151}=true := by decide +kernel

theorem hc3972 : searchClosed 50 11 {47,53,127,211,421,563,1523}=true := by decide +kernel

theorem hc3973 : searchClosed 51 10 {47,53,127,211,421,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,421,563}) [{47,53,127,211,421,563},{47,53,127,211,421,563,1151},{47,53,127,211,421,563,1523}] (by decide +kernel) ⟨hc3970,hc3971,hc3972,True.intro⟩

theorem hc3974 : searchClosed 50 11 {47,53,127,211,421,751}=true := by decide +kernel

theorem hc3975 : searchClosed 50 11 {47,53,127,211,421,751,1151}=true := by decide +kernel

theorem hc3976 : searchClosed 50 11 {47,53,127,211,421,751,1523}=true := by decide +kernel

theorem hc3977 : searchClosed 50 11 {47,53,127,211,421,751,1151,1523}=true := by decide +kernel

theorem hc3978 : searchClosed 51 10 {47,53,127,211,421,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,421,751}) [{47,53,127,211,421,751},{47,53,127,211,421,751,1151},{47,53,127,211,421,751,1523},{47,53,127,211,421,751,1151,1523}] (by decide +kernel) ⟨hc3974,hc3975,hc3976,hc3977,True.intro⟩

theorem hc3979 : searchClosed 51 10 {47,53,127,211,421,761}=true := by decide +kernel

theorem hc3980 : searchClosed 51 10 {47,53,127,211,421,863}=true := by decide +kernel

theorem hc3981 : searchClosed 50 11 {47,53,127,211,421,563,761}=true := by decide +kernel

theorem hc3982 : searchClosed 51 10 {47,53,127,211,421,563,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,421,563,761}) [{47,53,127,211,421,563,761}] (by decide +kernel) ⟨hc3981,True.intro⟩

theorem hc3983 : searchClosed 50 11 {47,53,127,211,421,751,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
