import SeedBudget.HalfTableParts.Part072

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1488 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,3061,6121}=true := close_split (k:=19) (L:=13) (P:={47,53,127,191,211,383,421,751,1531,3061,6121}) [{47,53,127,191,211,383,421,751,1531,3061,6121},{47,53,127,191,211,383,421,751,1531,3061,6121,12241}] (by decide +kernel) ⟨hc1484,hc1487,True.intro⟩

theorem hc1489 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,8191}=true := by decide +kernel

theorem hc1490 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,8191,16381}=true := by decide +kernel

theorem hc1491 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,3061,8191}=true := close_split (k:=19) (L:=13) (P:={47,53,127,191,211,383,421,751,1531,3061,8191}) [{47,53,127,191,211,383,421,751,1531,3061,8191},{47,53,127,191,211,383,421,751,1531,3061,8191,16381}] (by decide +kernel) ⟨hc1489,hc1490,True.intro⟩

theorem hc1492 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1493 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,53887}=true := by decide +kernel

theorem hc1494 : searchClosed 18 15 {47,53,127,191,211,383,421,751,1531,3061,6007,6121}=true := close_split (k:=17) (L:=15) (P:={47,53,127,191,211,383,421,751,1531,3061,6007,6121}) [{47,53,127,191,211,383,421,751,1531,3061,6007,6121},{47,53,127,191,211,383,421,751,1531,3061,6007,6121,53887}] (by decide +kernel) ⟨hc1492,hc1493,True.intro⟩

theorem hc1495 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6007,6121}=true := close_split (k:=18) (L:=14) (P:={47,53,127,191,211,383,421,751,1531,3061,6007,6121}) [{47,53,127,191,211,383,421,751,1531,3061,6007,6121}] (by decide +kernel) ⟨hc1494,True.intro⟩

theorem hc1496 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,12241}=true := by decide +kernel

theorem hc1497 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,12241,53887}=true := by decide +kernel

theorem hc1498 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,12241,53887,97927}=true := by decide +kernel

theorem hc1499 : searchClosed 16 17 {47,53,127,191,211,383,421,751,1531,3061,6007,6121,12241,53887,107773}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
