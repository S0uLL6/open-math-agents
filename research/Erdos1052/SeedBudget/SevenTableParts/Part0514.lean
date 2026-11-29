import SeedBudget.SevenTableParts.Part0513

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5754 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,8191,9007}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,8191,9007}) [{47,53,127,191,211,383,421,563,1531,8191,9007},{47,53,127,191,211,383,421,563,1531,8191,9007,18013}] (by decide +kernel) ⟨hc5748,hc5753,True.intro⟩

theorem hc5755 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,16381}=true := by decide +kernel

theorem hc5756 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,16381,48991}=true := by decide +kernel

theorem hc5757 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,16381,53887}=true := by decide +kernel

theorem hc5758 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,16381,48991,53887}=true := by decide +kernel

theorem hc5759 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,8191,16381}) [{47,53,127,191,211,383,421,563,1531,8191,16381},{47,53,127,191,211,383,421,563,1531,8191,16381,48991},{47,53,127,191,211,383,421,563,1531,8191,16381,53887},{47,53,127,191,211,383,421,563,1531,8191,16381,48991,53887}] (by decide +kernel) ⟨hc5755,hc5756,hc5757,hc5758,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
