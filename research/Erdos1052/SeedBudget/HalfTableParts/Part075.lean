import SeedBudget.HalfTableParts.Part074

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1512 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1513 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381}=true := by decide +kernel

theorem hc1514 : searchClosed 17 16 {47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381,53887}=true := by decide +kernel

theorem hc1515 : searchClosed 18 15 {47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381}=true := close_split (k:=17) (L:=15) (P:={47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381}) [{47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381},{47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381,53887}] (by decide +kernel) ⟨hc1513,hc1514,True.intro⟩

theorem hc1516 : searchClosed 19 14 {47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381}=true := close_split (k:=18) (L:=14) (P:={47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381}) [{47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381}] (by decide +kernel) ⟨hc1515,True.intro⟩

theorem hc1517 : searchClosed 20 13 {47,53,127,191,211,383,421,751,1531,3061,6007,8191}=true := close_split (k:=19) (L:=13) (P:={47,53,127,191,211,383,421,751,1531,3061,6007,8191}) [{47,53,127,191,211,383,421,751,1531,3061,6007,8191},{47,53,127,191,211,383,421,751,1531,3061,6007,8191,16381}] (by decide +kernel) ⟨hc1512,hc1516,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
