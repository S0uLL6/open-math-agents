import SeedBudget.HalfTableParts.Part070

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1464 : searchClosed 22 11 {47,53,127,191,211,383,421,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,383,421,1531}) [{47,53,127,191,211,383,421,1531},{47,53,127,191,211,383,421,1531,3061}] (by decide +kernel) ⟨hc1454,hc1463,True.intro⟩

theorem hc1465 : searchClosed 23 10 {47,53,127,191,211,383,421}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,383,421}) [{47,53,127,191,211,383,421},{47,53,127,191,211,383,421,1531}] (by decide +kernel) ⟨hc1453,hc1464,True.intro⟩

theorem hc1466 : searchClosed 20 13 {47,53,127,191,211,383,421,751}=true := by decide +kernel

theorem hc1467 : searchClosed 20 13 {47,53,127,191,211,383,421,751,6007}=true := by decide +kernel

theorem hc1468 : searchClosed 20 13 {47,53,127,191,211,383,421,751,8191}=true := by decide +kernel

theorem hc1469 : searchClosed 20 13 {47,53,127,191,211,383,421,751,6007,8191}=true := by decide +kernel

theorem hc1470 : searchClosed 21 12 {47,53,127,191,211,383,421,751}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,383,421,751}) [{47,53,127,191,211,383,421,751},{47,53,127,191,211,383,421,751,6007},{47,53,127,191,211,383,421,751,8191},{47,53,127,191,211,383,421,751,6007,8191}] (by decide +kernel) ⟨hc1466,hc1467,hc1468,hc1469,True.intro⟩

theorem hc1471 : searchClosed 22 11 {47,53,127,191,211,383,421,751}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,383,421,751}) [{47,53,127,191,211,383,421,751}] (by decide +kernel) ⟨hc1470,True.intro⟩

theorem hc1472 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531}=true := by decide +kernel

theorem hc1473 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,6007}=true := by decide +kernel

theorem hc1474 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,6007}=true := close_split (k:=19) (L:=13) (P:={47,53,127,191,211,383,421,751,1531,6007}) [{47,53,127,191,211,383,421,751,1531,6007}] (by decide +kernel) ⟨hc1473,True.intro⟩

theorem hc1475 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
