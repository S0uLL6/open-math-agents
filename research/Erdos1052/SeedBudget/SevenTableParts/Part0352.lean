import SeedBudget.SevenTableParts.Part0351

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3768 : searchClosed 49 12 {47,53,127,191,281,383,1123,1531}=true := by decide +kernel

theorem hc3769 : searchClosed 49 12 {47,53,127,191,281,383,1123,1531,3061}=true := by decide +kernel

theorem hc3770 : searchClosed 49 12 {47,53,127,191,281,383,1123,1531,3391}=true := by decide +kernel

theorem hc3771 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391}=true := by decide +kernel

theorem hc3772 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391,6121}=true := by decide +kernel

theorem hc3773 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391,6781}=true := by decide +kernel

theorem hc3774 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391,8191}=true := by decide +kernel

theorem hc3775 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391,6121,6781}=true := by decide +kernel

theorem hc3776 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391,6121,8191}=true := by decide +kernel

theorem hc3777 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391,6781,8191}=true := by decide +kernel

theorem hc3778 : searchClosed 48 13 {47,53,127,191,281,383,1123,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc3779 : searchClosed 49 12 {47,53,127,191,281,383,1123,1531,3061,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,281,383,1123,1531,3061,3391}) [{47,53,127,191,281,383,1123,1531,3061,3391},{47,53,127,191,281,383,1123,1531,3061,3391,6121},{47,53,127,191,281,383,1123,1531,3061,3391,6781},{47,53,127,191,281,383,1123,1531,3061,3391,8191},{47,53,127,191,281,383,1123,1531,3061,3391,6121,6781},{47,53,127,191,281,383,1123,1531,3061,3391,6121,8191},{47,53,127,191,281,383,1123,1531,3061,3391,6781,8191},{47,53,127,191,281,383,1123,1531,3061,3391,6121,6781,8191}] (by decide +kernel) ⟨hc3771,hc3772,hc3773,hc3774,hc3775,hc3776,hc3777,hc3778,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
