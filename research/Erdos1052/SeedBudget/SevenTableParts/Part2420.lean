import SeedBudget.SevenTableParts.Part2419

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10867 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,783421,1048573}=true := close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,783421,1048573}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,391711,524287,783421,1048573}] (by decide +kernel) ⟨hc10866,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
