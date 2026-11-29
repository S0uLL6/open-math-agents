import SeedBudget.SevenTableParts.Part0368

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4008 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4009 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4010 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061,6143,8191}=true := by decide +kernel

theorem hc4011 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc4012 : searchClosed 49 12 {47,53,127,211,281,383,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,1531,3061}) [{47,53,127,211,281,383,1531,3061},{47,53,127,211,281,383,1531,3061,6121},{47,53,127,211,281,383,1531,3061,6143},{47,53,127,211,281,383,1531,3061,8191},{47,53,127,211,281,383,1531,3061,6121,6143},{47,53,127,211,281,383,1531,3061,6121,8191},{47,53,127,211,281,383,1531,3061,6143,8191},{47,53,127,211,281,383,1531,3061,6121,6143,8191}] (by decide +kernel) ⟨hc4004,hc4005,hc4006,hc4007,hc4008,hc4009,hc4010,hc4011,True.intro⟩

theorem hc4013 : searchClosed 49 12 {47,53,127,211,281,383,1531,3371}=true := by decide +kernel

theorem hc4014 : searchClosed 49 12 {47,53,127,211,281,383,1531,2531,3061}=true := by decide +kernel

theorem hc4015 : searchClosed 49 12 {47,53,127,211,281,383,1531,3061,3371}=true := by decide +kernel

theorem hc4016 : searchClosed 50 11 {47,53,127,211,281,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,1531}) [{47,53,127,211,281,383,1531},{47,53,127,211,281,383,1531,2531},{47,53,127,211,281,383,1531,3061},{47,53,127,211,281,383,1531,3371},{47,53,127,211,281,383,1531,2531,3061},{47,53,127,211,281,383,1531,3061,3371}] (by decide +kernel) ⟨hc4002,hc4003,hc4012,hc4013,hc4014,hc4015,True.intro⟩

theorem hc4017 : searchClosed 50 11 {47,53,127,211,281,383,1123,1523}=true := by decide +kernel

theorem hc4018 : searchClosed 49 12 {47,53,127,211,281,383,1123,1531}=true := by decide +kernel

theorem hc4019 : searchClosed 49 12 {47,53,127,211,281,383,1123,1531,2531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
