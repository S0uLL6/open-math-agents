import SeedBudget.SevenTableParts.Part0358

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3864 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061,6121}=true := by decide +kernel

theorem hc3865 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061,8191}=true := by decide +kernel

theorem hc3866 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061,6091,6121}=true := by decide +kernel

theorem hc3867 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061,6091,8191}=true := by decide +kernel

theorem hc3868 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061,6121,8191}=true := by decide +kernel

theorem hc3869 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061,6091,6121,8191}=true := by decide +kernel

theorem hc3870 : searchClosed 49 12 {47,53,127,211,383,563,1523,1531,2251,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,563,1523,1531,2251,3061}) [{47,53,127,211,383,563,1523,1531,2251,3061},{47,53,127,211,383,563,1523,1531,2251,3061,6091},{47,53,127,211,383,563,1523,1531,2251,3061,6121},{47,53,127,211,383,563,1523,1531,2251,3061,8191},{47,53,127,211,383,563,1523,1531,2251,3061,6091,6121},{47,53,127,211,383,563,1523,1531,2251,3061,6091,8191},{47,53,127,211,383,563,1523,1531,2251,3061,6121,8191},{47,53,127,211,383,563,1523,1531,2251,3061,6091,6121,8191}] (by decide +kernel) ⟨hc3862,hc3863,hc3864,hc3865,hc3866,hc3867,hc3868,hc3869,True.intro⟩

theorem hc3871 : searchClosed 50 11 {47,53,127,211,383,563,1523,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,563,1523,1531}) [{47,53,127,211,383,563,1523,1531},{47,53,127,211,383,563,1523,1531,2251},{47,53,127,211,383,563,1523,1531,3061},{47,53,127,211,383,563,1523,1531,2251,3061}] (by decide +kernel) ⟨hc3852,hc3853,hc3861,hc3870,True.intro⟩

theorem hc3872 : searchClosed 51 10 {47,53,127,211,383,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383,563}) [{47,53,127,211,383,563},{47,53,127,211,383,563,1523},{47,53,127,211,383,563,1531},{47,53,127,211,383,563,1523,1531}] (by decide +kernel) ⟨hc3841,hc3842,hc3851,hc3871,True.intro⟩

theorem hc3873 : searchClosed 50 11 {47,53,127,211,383,751}=true := by decide +kernel

theorem hc3874 : searchClosed 50 11 {47,53,127,211,383,751,1151}=true := by decide +kernel

theorem hc3875 : searchClosed 50 11 {47,53,127,211,383,751,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
