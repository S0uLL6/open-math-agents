import SeedBudget.SevenTableParts.Part0510

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5736 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,9007,18013}=true := by decide +kernel

theorem hc5737 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,9007,18013,48991}=true := by decide +kernel

theorem hc5738 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,9007,18013,53887}=true := by decide +kernel

theorem hc5739 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,9007,18013,48991,53887}=true := by decide +kernel

theorem hc5740 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,9007,18013}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,9007,18013}) [{47,53,127,191,211,383,421,563,1531,9007,18013},{47,53,127,191,211,383,421,563,1531,9007,18013,48991},{47,53,127,191,211,383,421,563,1531,9007,18013,53887},{47,53,127,191,211,383,421,563,1531,9007,18013,48991,53887}] (by decide +kernel) ⟨hc5736,hc5737,hc5738,hc5739,True.intro⟩

theorem hc5741 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,9007}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,9007}) [{47,53,127,191,211,383,421,563,1531,9007},{47,53,127,191,211,383,421,563,1531,9007,18013}] (by decide +kernel) ⟨hc5735,hc5740,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
