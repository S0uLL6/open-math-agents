import SeedBudget.SevenTableParts.Part0223

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3069 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071}=true := close_split (k:=41) (L:=19) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,131071}] (by decide +kernel) ⟨hc3068,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
