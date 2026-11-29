import SeedBudget.SevenTableParts.Part0511

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5742 : searchClosed 48 13 {47,53,127,191,211,383,421,563,1531}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,563,1531}) [{47,53,127,191,211,383,421,563,1531},{47,53,127,191,211,383,421,563,1531,9007}] (by decide +kernel) ⟨hc5734,hc5741,True.intro⟩

theorem hc5743 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,8191}=true := by decide +kernel

theorem hc5744 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007}=true := by decide +kernel

theorem hc5745 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007,48991}=true := by decide +kernel

theorem hc5746 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007,53887}=true := by decide +kernel

theorem hc5747 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007,48991,53887}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
