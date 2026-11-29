import SeedBudget.SevenTableParts.Part0514

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5760 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,383,421,563,1531,8191,16381}) [{47,53,127,191,211,383,421,563,1531,8191,16381}] (by decide +kernel) ⟨hc5759,True.intro⟩

theorem hc5761 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007,16381}=true := by decide +kernel

theorem hc5762 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007,16381,48991}=true := by decide +kernel

theorem hc5763 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007,16381,53887}=true := by decide +kernel

theorem hc5764 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,8191,9007,16381,48991,53887}=true := by decide +kernel

theorem hc5765 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,8191,9007,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,383,421,563,1531,8191,9007,16381}) [{47,53,127,191,211,383,421,563,1531,8191,9007,16381},{47,53,127,191,211,383,421,563,1531,8191,9007,16381,48991},{47,53,127,191,211,383,421,563,1531,8191,9007,16381,53887},{47,53,127,191,211,383,421,563,1531,8191,9007,16381,48991,53887}] (by decide +kernel) ⟨hc5761,hc5762,hc5763,hc5764,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
