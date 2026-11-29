import SeedBudget.SevenTableParts.Part0187

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2970 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,131071,195967}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,131071,195967}) [{47,53,71,211,383,421,751,1531,8191,16381,131071,195967},{47,53,71,211,383,421,751,1531,8191,16381,131071,195967,524287}] (by decide +kernel) ⟨hc2968,hc2969,True.intro⟩

theorem hc2971 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381,131071}) [{47,53,71,211,383,421,751,1531,8191,16381,131071},{47,53,71,211,383,421,751,1531,8191,16381,131071,195967}] (by decide +kernel) ⟨hc2967,hc2970,True.intro⟩

theorem hc2972 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,119563,131071}=true := by decide +kernel

theorem hc2973 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,119563,131071,524287}=true := by decide +kernel

theorem hc2974 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,119563,131071}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,119563,131071}) [{47,53,71,211,383,421,751,1531,8191,16381,119563,131071},{47,53,71,211,383,421,751,1531,8191,16381,119563,131071,524287}] (by decide +kernel) ⟨hc2972,hc2973,True.intro⟩

theorem hc2975 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,119563,131071,195967}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
