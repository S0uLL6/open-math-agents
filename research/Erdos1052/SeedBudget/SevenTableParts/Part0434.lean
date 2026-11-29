import SeedBudget.SevenTableParts.Part0433

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4968 : searchClosed 50 11 {47,53,127,191,211,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,1531}) [{47,53,127,191,211,383,1531},{47,53,127,191,211,383,1531,2531},{47,53,127,191,211,383,1531,3061},{47,53,127,191,211,383,1531,2531,3061}] (by decide +kernel) ⟨hc4952,hc4953,hc4966,hc4967,True.intro⟩

theorem hc4969 : searchClosed 49 12 {47,53,127,191,211,383,1523,1531}=true := by decide +kernel

theorem hc4970 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061}=true := by decide +kernel

theorem hc4971 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061,6091}=true := by decide +kernel

theorem hc4972 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061,6121}=true := by decide +kernel

theorem hc4973 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061,8191}=true := by decide +kernel

theorem hc4974 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc4975 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc4976 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4977 : searchClosed 48 13 {47,53,127,191,211,383,1523,1531,3061,6091,6121,8191}=true := by decide +kernel

theorem hc4978 : searchClosed 49 12 {47,53,127,191,211,383,1523,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,1523,1531,3061}) [{47,53,127,191,211,383,1523,1531,3061},{47,53,127,191,211,383,1523,1531,3061,6091},{47,53,127,191,211,383,1523,1531,3061,6121},{47,53,127,191,211,383,1523,1531,3061,8191},{47,53,127,191,211,383,1523,1531,3061,6091,6121},{47,53,127,191,211,383,1523,1531,3061,6091,8191},{47,53,127,191,211,383,1523,1531,3061,6121,8191},{47,53,127,191,211,383,1523,1531,3061,6091,6121,8191}] (by decide +kernel) ⟨hc4970,hc4971,hc4972,hc4973,hc4974,hc4975,hc4976,hc4977,True.intro⟩

theorem hc4979 : searchClosed 50 11 {47,53,127,191,211,383,1523,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,1523,1531}) [{47,53,127,191,211,383,1523,1531},{47,53,127,191,211,383,1523,1531,3061}] (by decide +kernel) ⟨hc4969,hc4978,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
