import SeedBudget.SevenTableParts.Part0190

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2994 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,48991,119563}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,119563}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,119563},{47,53,71,211,383,421,751,1531,8191,16381,48991,119563,524287}] (by decide +kernel) ⟨hc2988,hc2993,True.intro⟩

theorem hc2995 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381,48991,119563}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,119563}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,119563}] (by decide +kernel) ⟨hc2994,True.intro⟩

theorem hc2996 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,131071}=true := by decide +kernel

theorem hc2997 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,131071,862207}=true := by decide +kernel

theorem hc2998 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,48991,131071}=true := close_split (k:=41) (L:=19) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,131071}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,131071},{47,53,71,211,383,421,751,1531,8191,16381,48991,131071,862207}] (by decide +kernel) ⟨hc2996,hc2997,True.intro⟩

theorem hc2999 : searchClosed 41 20 {47,53,71,211,383,421,751,1531,8191,16381,48991,131071,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
