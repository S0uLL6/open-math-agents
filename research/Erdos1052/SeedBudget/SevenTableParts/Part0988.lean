import SeedBudget.SevenTableParts.Part0987

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6792 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061}=true := by decide +kernel

theorem hc6793 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,53887}=true := by decide +kernel

theorem hc6794 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,3061}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,3061}) [{47,53,127,191,211,383,421,563,1531,3061},{47,53,127,191,211,383,421,563,1531,3061,53887}] (by decide +kernel) ⟨hc6792,hc6793,True.intro⟩

theorem hc6795 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,3061}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,3061}) [{47,53,127,191,211,383,421,563,1531,3061}] (by decide +kernel) ⟨hc6794,True.intro⟩

theorem hc6796 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,9007}=true := by decide +kernel

theorem hc6797 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,9007,53887}=true := by decide +kernel

theorem hc6798 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,9007,53887,107773}=true := by decide +kernel

theorem hc6799 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,9007,53887,131071}=true := by decide +kernel

theorem hc6800 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,3061,9007,53887,107773,131071}=true := by decide +kernel

theorem hc6801 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,9007,53887}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,3061,9007,53887}) [{47,53,127,191,211,383,421,563,1531,3061,9007,53887},{47,53,127,191,211,383,421,563,1531,3061,9007,53887,107773},{47,53,127,191,211,383,421,563,1531,3061,9007,53887,131071},{47,53,127,191,211,383,421,563,1531,3061,9007,53887,107773,131071}] (by decide +kernel) ⟨hc6797,hc6798,hc6799,hc6800,True.intro⟩

theorem hc6802 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,3061,9007}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,3061,9007}) [{47,53,127,191,211,383,421,563,1531,3061,9007},{47,53,127,191,211,383,421,563,1531,3061,9007,53887}] (by decide +kernel) ⟨hc6796,hc6801,True.intro⟩

theorem hc6803 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,3061,9007,18013}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
