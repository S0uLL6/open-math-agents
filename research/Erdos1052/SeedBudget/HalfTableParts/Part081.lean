import SeedBudget.HalfTableParts.Part080

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1554 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc1555 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,53887}=true := by decide +kernel

theorem hc1556 : searchClosed 18 15 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191}=true := close_split (k:=17) (L:=15) (P:={47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191}) [{47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191},{47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,53887}] (by decide +kernel) ⟨hc1554,hc1555,True.intro⟩

theorem hc1557 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191}=true := close_split (k:=18) (L:=14) (P:={47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191}) [{47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc1556,True.intro⟩

theorem hc1558 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241}=true := by decide +kernel

theorem hc1559 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,8191,12241,53887}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
