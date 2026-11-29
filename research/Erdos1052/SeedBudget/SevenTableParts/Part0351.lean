import SeedBudget.SevenTableParts.Part0350

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3756 : searchClosed 49 12 {47,53,127,191,281,383,1531,3061}=true := by decide +kernel

theorem hc3757 : searchClosed 49 12 {47,53,127,191,281,383,1531,3391}=true := by decide +kernel

theorem hc3758 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391}=true := by decide +kernel

theorem hc3759 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391,6121}=true := by decide +kernel

theorem hc3760 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391,6781}=true := by decide +kernel

theorem hc3761 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391,8191}=true := by decide +kernel

theorem hc3762 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391,6121,6781}=true := by decide +kernel

theorem hc3763 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391,6121,8191}=true := by decide +kernel

theorem hc3764 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391,6781,8191}=true := by decide +kernel

theorem hc3765 : searchClosed 48 13 {47,53,127,191,281,383,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc3766 : searchClosed 49 12 {47,53,127,191,281,383,1531,3061,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,281,383,1531,3061,3391}) [{47,53,127,191,281,383,1531,3061,3391},{47,53,127,191,281,383,1531,3061,3391,6121},{47,53,127,191,281,383,1531,3061,3391,6781},{47,53,127,191,281,383,1531,3061,3391,8191},{47,53,127,191,281,383,1531,3061,3391,6121,6781},{47,53,127,191,281,383,1531,3061,3391,6121,8191},{47,53,127,191,281,383,1531,3061,3391,6781,8191},{47,53,127,191,281,383,1531,3061,3391,6121,6781,8191}] (by decide +kernel) ⟨hc3758,hc3759,hc3760,hc3761,hc3762,hc3763,hc3764,hc3765,True.intro⟩

theorem hc3767 : searchClosed 50 11 {47,53,127,191,281,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,281,383,1531}) [{47,53,127,191,281,383,1531},{47,53,127,191,281,383,1531,3061},{47,53,127,191,281,383,1531,3391},{47,53,127,191,281,383,1531,3061,3391}] (by decide +kernel) ⟨hc3755,hc3756,hc3757,hc3766,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
