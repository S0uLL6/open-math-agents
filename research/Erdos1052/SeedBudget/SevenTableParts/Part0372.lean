import SeedBudget.SevenTableParts.Part0371

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4056 : searchClosed 50 11 {47,53,127,211,281,383,1123,1523,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,1123,1523,1531}) [{47,53,127,211,281,383,1123,1523,1531},{47,53,127,211,281,383,1123,1523,1531,3061}] (by decide +kernel) ⟨hc4046,hc4055,True.intro⟩

theorem hc4057 : searchClosed 51 10 {47,53,127,211,281,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,281,383}) [{47,53,127,211,281,383},{47,53,127,211,281,383,1123},{47,53,127,211,281,383,1523},{47,53,127,211,281,383,1531},{47,53,127,211,281,383,1123,1523},{47,53,127,211,281,383,1123,1531},{47,53,127,211,281,383,1523,1531},{47,53,127,211,281,383,1123,1523,1531}] (by decide +kernel) ⟨hc3996,hc4000,hc4001,hc4016,hc4017,hc4034,hc4045,hc4056,True.intro⟩

theorem hc4058 : searchClosed 50 11 {47,53,127,211,281,383,761}=true := by decide +kernel

theorem hc4059 : searchClosed 50 11 {47,53,127,211,281,383,761,1123}=true := by decide +kernel

theorem hc4060 : searchClosed 49 12 {47,53,127,211,281,383,761,1531}=true := by decide +kernel

theorem hc4061 : searchClosed 49 12 {47,53,127,211,281,383,761,1531,3061}=true := by decide +kernel

theorem hc4062 : searchClosed 50 11 {47,53,127,211,281,383,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,761,1531}) [{47,53,127,211,281,383,761,1531},{47,53,127,211,281,383,761,1531,3061}] (by decide +kernel) ⟨hc4060,hc4061,True.intro⟩

theorem hc4063 : searchClosed 49 12 {47,53,127,211,281,383,761,1123,1531}=true := by decide +kernel

theorem hc4064 : searchClosed 48 13 {47,53,127,211,281,383,761,1123,1531,3061}=true := by decide +kernel

theorem hc4065 : searchClosed 48 13 {47,53,127,211,281,383,761,1123,1531,3061,6121}=true := by decide +kernel

theorem hc4066 : searchClosed 48 13 {47,53,127,211,281,383,761,1123,1531,3061,8191}=true := by decide +kernel

theorem hc4067 : searchClosed 48 13 {47,53,127,211,281,383,761,1123,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4068 : searchClosed 49 12 {47,53,127,211,281,383,761,1123,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,761,1123,1531,3061}) [{47,53,127,211,281,383,761,1123,1531,3061},{47,53,127,211,281,383,761,1123,1531,3061,6121},{47,53,127,211,281,383,761,1123,1531,3061,8191},{47,53,127,211,281,383,761,1123,1531,3061,6121,8191}] (by decide +kernel) ⟨hc4064,hc4065,hc4066,hc4067,True.intro⟩

theorem hc4069 : searchClosed 50 11 {47,53,127,211,281,383,761,1123,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,761,1123,1531}) [{47,53,127,211,281,383,761,1123,1531},{47,53,127,211,281,383,761,1123,1531,3061}] (by decide +kernel) ⟨hc4063,hc4068,True.intro⟩

theorem hc4070 : searchClosed 51 10 {47,53,127,211,281,383,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,281,383,761}) [{47,53,127,211,281,383,761},{47,53,127,211,281,383,761,1123},{47,53,127,211,281,383,761,1531},{47,53,127,211,281,383,761,1123,1531}] (by decide +kernel) ⟨hc4058,hc4059,hc4062,hc4069,True.intro⟩

theorem hc4071 : searchClosed 52 9 {47,53,127,211,281,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,281,383}) [{47,53,127,211,281,383},{47,53,127,211,281,383,761}] (by decide +kernel) ⟨hc4057,hc4070,True.intro⟩

theorem hc4072 : searchClosed 48 13 {47,53,127,211,281,421,5051}=true := by decide +kernel

theorem hc4073 : searchClosed 48 13 {47,53,127,211,281,421,6143}=true := by decide +kernel

theorem hc4074 : searchClosed 48 13 {47,53,127,211,281,421,7577}=true := by decide +kernel

theorem hc4075 : searchClosed 48 13 {47,53,127,211,281,421,8191}=true := by decide +kernel

theorem hc4076 : searchClosed 48 13 {47,53,127,211,281,421,5051,6143}=true := by decide +kernel

theorem hc4077 : searchClosed 48 13 {47,53,127,211,281,421,5051,8191}=true := by decide +kernel

theorem hc4078 : searchClosed 48 13 {47,53,127,211,281,421,6143,8191}=true := by decide +kernel

theorem hc4079 : searchClosed 48 13 {47,53,127,211,281,421,7577,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
