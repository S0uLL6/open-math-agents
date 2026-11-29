import SeedBudget.SevenTableParts.Part0449

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5100 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,3061,6007}=true := by decide +kernel

theorem hc5101 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,3061,6121}=true := by decide +kernel

theorem hc5102 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,3061,8191}=true := by decide +kernel

theorem hc5103 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,3061,6007,6121}=true := by decide +kernel

theorem hc5104 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,3061,6007,8191}=true := by decide +kernel

theorem hc5105 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,3061,6121,8191}=true := by decide +kernel

theorem hc5106 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,2531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc5107 : searchClosed 49 12 {47,53,127,191,211,383,751,1531,2531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,1531,2531,3061}) [{47,53,127,191,211,383,751,1531,2531,3061},{47,53,127,191,211,383,751,1531,2531,3061,6007},{47,53,127,191,211,383,751,1531,2531,3061,6121},{47,53,127,191,211,383,751,1531,2531,3061,8191},{47,53,127,191,211,383,751,1531,2531,3061,6007,6121},{47,53,127,191,211,383,751,1531,2531,3061,6007,8191},{47,53,127,191,211,383,751,1531,2531,3061,6121,8191},{47,53,127,191,211,383,751,1531,2531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc5099,hc5100,hc5101,hc5102,hc5103,hc5104,hc5105,hc5106,True.intro⟩

theorem hc5108 : searchClosed 50 11 {47,53,127,191,211,383,751,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,751,1531}) [{47,53,127,191,211,383,751,1531},{47,53,127,191,211,383,751,1531,2531},{47,53,127,191,211,383,751,1531,3061},{47,53,127,191,211,383,751,1531,2531,3061}] (by decide +kernel) ⟨hc5060,hc5065,hc5098,hc5107,True.intro⟩

theorem hc5109 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531}=true := by decide +kernel

theorem hc5110 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,6007}=true := by decide +kernel

theorem hc5111 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,1531,6091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
