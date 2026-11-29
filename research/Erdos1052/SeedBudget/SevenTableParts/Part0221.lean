import SeedBudget.SevenTableParts.Part0220

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3054 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887}=true := by decide +kernel

theorem hc3055 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,524287}=true := by decide +kernel

theorem hc3056 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,524287,1048573}=true := by decide +kernel

theorem hc3057 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,524287}=true := close_split (k:=41) (L:=19) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,524287}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,524287},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,524287,1048573}] (by decide +kernel) ⟨hc3055,hc3056,True.intro⟩

theorem hc3058 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,524287}] (by decide +kernel) ⟨hc3054,hc3057,True.intro⟩

theorem hc3059 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887}] (by decide +kernel) ⟨hc3058,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
