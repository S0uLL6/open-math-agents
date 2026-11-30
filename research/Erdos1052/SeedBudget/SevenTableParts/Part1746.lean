import SeedBudget.SevenTableParts.Part1745

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10073 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,1048447}=true := close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,1048447}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,1048447},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,1048447,2096893}] (by decide +kernel) ⟨hc10071,hc10072,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
