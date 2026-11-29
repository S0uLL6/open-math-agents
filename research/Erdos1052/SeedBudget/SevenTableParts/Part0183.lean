import SeedBudget.SevenTableParts.Part0182

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2937 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071}) [{47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071},{47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071,524287}] (by decide +kernel) ⟨hc2935,hc2936,True.intro⟩

theorem hc2938 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071,262111}=true := by decide +kernel

theorem hc2939 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,48991,53887,107773,131071,262111,524221}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
