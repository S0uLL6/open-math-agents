import SeedBudget.SevenTableParts.Part0248

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3177 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287}=true := close_split (k:=40) (L:=20) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1163263}] (by decide +kernel) ⟨hc3129,hc3176,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
