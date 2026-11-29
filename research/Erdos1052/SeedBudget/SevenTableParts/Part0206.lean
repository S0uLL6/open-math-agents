import SeedBudget.SevenTableParts.Part0205

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3040 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,53887,131071,195967}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,53887,131071,195967}) [{47,53,71,211,383,421,751,1531,8191,16381,53887,131071,195967},{47,53,71,211,383,421,751,1531,8191,16381,53887,131071,195967,524287}] (by decide +kernel) ⟨hc3038,hc3039,True.intro⟩

theorem hc3041 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381,53887,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381,53887,131071}) [{47,53,71,211,383,421,751,1531,8191,16381,53887,131071},{47,53,71,211,383,421,751,1531,8191,16381,53887,131071,195967}] (by decide +kernel) ⟨hc3037,hc3040,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
