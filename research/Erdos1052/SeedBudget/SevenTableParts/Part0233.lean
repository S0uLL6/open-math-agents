import SeedBudget.SevenTableParts.Part0232

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3084 : searchClosed 37 24 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,16777183}=true := by decide +kernel

theorem hc3085 : searchClosed 38 23 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287}=true := close_split (k:=37) (L:=23) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,16777183}] (by decide +kernel) ⟨hc3083,hc3084,True.intro⟩

theorem hc3086 : searchClosed 37 24 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,6152191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
