import SeedBudget.SevenTableParts.Part0218

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3050 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,53887,107773,131071,195967,524287}=true := close_split (k:=41) (L:=19) (P:={47,53,71,211,383,421,751,1531,8191,16381,53887,107773,131071,195967,524287}) [{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,131071,195967,524287},{47,53,71,211,383,421,751,1531,8191,16381,53887,107773,131071,195967,524287,1048573}] (by decide +kernel) ⟨hc3048,hc3049,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
