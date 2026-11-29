import SeedBudget.HalfTableParts.Part077

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1530 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,24481}=true := by decide +kernel

theorem hc1531 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,24481,53887}=true := by decide +kernel

theorem hc1532 : searchClosed 18 15 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,24481}=true := close_split (k:=17) (L:=15) (P:={47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,24481}) [{47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,24481},{47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,24481,53887}] (by decide +kernel) ⟨hc1530,hc1531,True.intro⟩

theorem hc1533 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241}=true := close_split (k:=18) (L:=14) (P:={47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241}) [{47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241},{47,53,127,191,211,383,421,751,1531,3061,6121,8191,12241,24481}] (by decide +kernel) ⟨hc1529,hc1532,True.intro⟩

theorem hc1534 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc1535 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6121,8191,16381,53887}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
