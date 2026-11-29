import SeedBudget.SevenTableParts.Part0367

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3996 : searchClosed 50 11 {47,53,127,211,281,383}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383}) [{47,53,127,211,281,383},{47,53,127,211,281,383,2297},{47,53,127,211,281,383,2531},{47,53,127,211,281,383,3371}] (by decide +kernel) ⟨hc3992,hc3993,hc3994,hc3995,True.intro⟩

theorem hc3997 : searchClosed 49 12 {47,53,127,211,281,383,1123}=true := by decide +kernel

theorem hc3998 : searchClosed 49 12 {47,53,127,211,281,383,1123,2297}=true := by decide +kernel

theorem hc3999 : searchClosed 49 12 {47,53,127,211,281,383,1123,2531}=true := by decide +kernel

theorem hc4000 : searchClosed 50 11 {47,53,127,211,281,383,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,1123}) [{47,53,127,211,281,383,1123},{47,53,127,211,281,383,1123,2297},{47,53,127,211,281,383,1123,2531}] (by decide +kernel) ⟨hc3997,hc3998,hc3999,True.intro⟩

theorem hc4001 : searchClosed 50 11 {47,53,127,211,281,383,1523}=true := by decide +kernel

theorem hc4002 : searchClosed 49 12 {47,53,127,211,281,383,1531}=true := by decide +kernel

theorem hc4003 : searchClosed 49 12 {47,53,127,211,281,383,1531,2531}=true := by decide +kernel

theorem hc4004 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061}=true := by decide +kernel

theorem hc4005 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061,6121}=true := by decide +kernel

theorem hc4006 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061,6143}=true := by decide +kernel

theorem hc4007 : searchClosed 48 13 {47,53,127,211,281,383,1531,3061,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
