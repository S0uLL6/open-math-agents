import SeedBudget.SevenTableParts.Part0172

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2856 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,48991,119563,262111}=true := by decide +kernel

theorem hc2857 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,48991,119563}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,48991,119563}) [{47,53,71,211,383,421,751,1531,8191,48991,119563},{47,53,71,211,383,421,751,1531,8191,48991,119563,262111}] (by decide +kernel) ⟨hc2855,hc2856,True.intro⟩

theorem hc2858 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,48991,131071}=true := by decide +kernel

theorem hc2859 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,48991,131071,262111}=true := by decide +kernel

theorem hc2860 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,48991,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,48991,131071}) [{47,53,71,211,383,421,751,1531,8191,48991,131071},{47,53,71,211,383,421,751,1531,8191,48991,131071,262111}] (by decide +kernel) ⟨hc2858,hc2859,True.intro⟩

theorem hc2861 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,48991,119563,131071}=true := by decide +kernel

theorem hc2862 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,48991,119563,131071,262111}=true := by decide +kernel

theorem hc2863 : searchClosed 44 17 {47,53,71,211,383,421,751,1531,8191,48991,119563,131071}=true := close_split (k:=43) (L:=17) (P:={47,53,71,211,383,421,751,1531,8191,48991,119563,131071}) [{47,53,71,211,383,421,751,1531,8191,48991,119563,131071},{47,53,71,211,383,421,751,1531,8191,48991,119563,131071,262111}] (by decide +kernel) ⟨hc2861,hc2862,True.intro⟩

theorem hc2864 : searchClosed 45 16 {47,53,71,211,383,421,751,1531,8191,48991}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,383,421,751,1531,8191,48991}) [{47,53,71,211,383,421,751,1531,8191,48991},{47,53,71,211,383,421,751,1531,8191,48991,119563},{47,53,71,211,383,421,751,1531,8191,48991,131071},{47,53,71,211,383,421,751,1531,8191,48991,119563,131071}] (by decide +kernel) ⟨hc2854,hc2857,hc2860,hc2863,True.intro⟩

theorem hc2865 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,53887}=true := by decide +kernel

theorem hc2866 : searchClosed 43 18 {47,53,71,211,383,421,751,1531,8191,53887,195967}=true := by decide +kernel

theorem hc2867 : searchClosed 42 19 {47,53,71,211,383,421,751,1531,8191,53887,262111}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
