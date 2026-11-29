import SeedBudget.SevenTableParts.Part0265

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3241 : searchClosed 38 23 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,1163263,4194271}=true := close_split (k:=37) (L:=23) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,1163263,4194271}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1048573,1163263,4194271}] (by decide +kernel) ⟨hc3240,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
