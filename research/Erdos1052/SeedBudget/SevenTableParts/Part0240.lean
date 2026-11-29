import SeedBudget.SevenTableParts.Part0239

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3129 : searchClosed 40 21 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287}) [{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287},{47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,4194271}] (by decide +kernel) ⟨hc3089,hc3128,True.intro⟩

theorem hc3130 : searchClosed 37 24 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1163263}=true := by decide +kernel

theorem hc3131 : searchClosed 37 24 {47,53,71,211,383,421,751,1531,8191,16381,48991,53887,107773,131071,524287,1163263,16777183}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
