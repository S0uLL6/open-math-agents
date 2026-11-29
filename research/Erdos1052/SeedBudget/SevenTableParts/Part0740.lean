import SeedBudget.SevenTableParts.Part0739

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6348 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,8191,16381}=true := close_split (k:=43) (L:=17) (P:={47,53,127,191,211,383,421,563,1531,2251,8191,16381}) [{47,53,127,191,211,383,421,563,1531,2251,8191,16381},{47,53,127,191,211,383,421,563,1531,2251,8191,16381,195967}] (by decide +kernel) ⟨hc6346,hc6347,True.intro⟩

theorem hc6349 : searchClosed 43 18 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,72031}=true := by decide +kernel

theorem hc6350 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,72031,144061}=true := by decide +kernel

theorem hc6351 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,72031,144061,388111}=true := by decide +kernel

theorem hc6352 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,72031,144061,524287}=true := by decide +kernel

theorem hc6353 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,72031,144061,388111,524287}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
