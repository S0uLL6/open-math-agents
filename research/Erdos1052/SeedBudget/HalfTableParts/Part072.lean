import SeedBudget.HalfTableParts.Part071

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1476 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,8191,16381}=true := by decide +kernel

theorem hc1477 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,8191}=true := close_split (k:=19) (L:=13) (P:={47,53,127,191,211,383,421,751,1531,8191}) [{47,53,127,191,211,383,421,751,1531,8191},{47,53,127,191,211,383,421,751,1531,8191,16381}] (by decide +kernel) ⟨hc1475,hc1476,True.intro⟩

theorem hc1478 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,6007,8191}=true := by decide +kernel

theorem hc1479 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,6007,8191,16381}=true := by decide +kernel

theorem hc1480 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,6007,8191}=true := close_split (k:=19) (L:=13) (P:={47,53,127,191,211,383,421,751,1531,6007,8191}) [{47,53,127,191,211,383,421,751,1531,6007,8191},{47,53,127,191,211,383,421,751,1531,6007,8191,16381}] (by decide +kernel) ⟨hc1478,hc1479,True.intro⟩

theorem hc1481 : searchClosed 21 12 {47,53,127,191,211,383,421,751,1531}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,383,421,751,1531}) [{47,53,127,191,211,383,421,751,1531},{47,53,127,191,211,383,421,751,1531,6007},{47,53,127,191,211,383,421,751,1531,8191},{47,53,127,191,211,383,421,751,1531,6007,8191}] (by decide +kernel) ⟨hc1472,hc1474,hc1477,hc1480,True.intro⟩

theorem hc1482 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,3061}=true := by decide +kernel

theorem hc1483 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,3061,6007}=true := by decide +kernel

theorem hc1484 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6121}=true := by decide +kernel

theorem hc1485 : searchClosed 18 15 {47,53,127,191,211,383,421,751,1531,3061,6121,12241}=true := by decide +kernel

theorem hc1486 : searchClosed 18 15 {47,53,127,191,211,383,421,751,1531,3061,6121,12241,24481}=true := by decide +kernel

theorem hc1487 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6121,12241}=true := close_split (k:=18) (L:=14) (P:={47,53,127,191,211,383,421,751,1531,3061,6121,12241}) [{47,53,127,191,211,383,421,751,1531,3061,6121,12241},{47,53,127,191,211,383,421,751,1531,3061,6121,12241,24481}] (by decide +kernel) ⟨hc1485,hc1486,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
