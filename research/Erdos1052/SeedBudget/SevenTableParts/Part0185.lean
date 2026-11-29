import SeedBudget.SevenTableParts.Part0184

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2952 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,195967}=true := by decide +kernel

theorem hc2953 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,195967,524287}=true := by decide +kernel

theorem hc2954 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,195967}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,195967}) [{47,53,71,211,383,421,751,1531,8191,16381,195967},{47,53,71,211,383,421,751,1531,8191,16381,195967,524287}] (by decide +kernel) ⟨hc2952,hc2953,True.intro⟩

theorem hc2955 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381}) [{47,53,71,211,383,421,751,1531,8191,16381},{47,53,71,211,383,421,751,1531,8191,16381,195967}] (by decide +kernel) ⟨hc2951,hc2954,True.intro⟩

theorem hc2956 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,119563}=true := by decide +kernel

theorem hc2957 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,119563,524287}=true := by decide +kernel

theorem hc2958 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,119563}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,119563}) [{47,53,71,211,383,421,751,1531,8191,16381,119563},{47,53,71,211,383,421,751,1531,8191,16381,119563,524287}] (by decide +kernel) ⟨hc2956,hc2957,True.intro⟩

theorem hc2959 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,119563,195967}=true := by decide +kernel

theorem hc2960 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,119563,195967,524287}=true := by decide +kernel

theorem hc2961 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,16381,119563,195967}=true := close_split (k:=42) (L:=18) (P:={47,53,71,211,383,421,751,1531,8191,16381,119563,195967}) [{47,53,71,211,383,421,751,1531,8191,16381,119563,195967},{47,53,71,211,383,421,751,1531,8191,16381,119563,195967,524287}] (by decide +kernel) ⟨hc2959,hc2960,True.intro⟩

theorem hc2962 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,16381,119563}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,16381,119563}) [{47,53,71,211,383,421,751,1531,8191,16381,119563},{47,53,71,211,383,421,751,1531,8191,16381,119563,195967}] (by decide +kernel) ⟨hc2958,hc2961,True.intro⟩

theorem hc2963 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,16381,131071}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
