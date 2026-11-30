import SeedBudget.SevenTableParts.Part2013

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10409 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,524287,776221}=true := close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,524287,776221}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,524287,776221},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,388111,524287,776221,1566847}] (by decide +kernel) ⟨hc10407,hc10408,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
