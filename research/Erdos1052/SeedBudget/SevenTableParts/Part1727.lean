import SeedBudget.SevenTableParts.Part1726

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10068 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,783421}=true := close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,783421}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,783421}] (by decide +kernel) ⟨hc10067,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
