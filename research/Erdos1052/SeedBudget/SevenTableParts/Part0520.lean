import SeedBudget.SevenTableParts.Part0519

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5802 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,2251}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,2251}) [{47,53,127,191,211,383,421,563,1531,2251},{47,53,127,191,211,383,421,563,1531,2251,48991},{47,53,127,191,211,383,421,563,1531,2251,53887},{47,53,127,191,211,383,421,563,1531,2251,48991,53887}] (by decide +kernel) ⟨hc5778,hc5783,hc5792,hc5801,True.intro⟩

theorem hc5803 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,2251}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,2251}) [{47,53,127,191,211,383,421,563,1531,2251}] (by decide +kernel) ⟨hc5802,True.intro⟩

theorem hc5804 : searchClosed 48 13 {47,53,127,191,211,383,421,563,1531,2251}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,563,1531,2251}) [{47,53,127,191,211,383,421,563,1531,2251}] (by decide +kernel) ⟨hc5803,True.intro⟩

theorem hc5805 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,8191}=true := by decide +kernel

theorem hc5806 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,2251,8191,72031}=true := by decide +kernel

theorem hc5807 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,2251,8191,72031,144061}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
