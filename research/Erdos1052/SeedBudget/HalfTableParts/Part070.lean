import SeedBudget.HalfTableParts.Part069

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1452 : searchClosed 21 12 {47,53,127,191,211,383,421}=true := by decide +kernel

theorem hc1453 : searchClosed 22 11 {47,53,127,191,211,383,421}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,383,421}) [{47,53,127,191,211,383,421}] (by decide +kernel) ⟨hc1452,True.intro⟩

theorem hc1454 : searchClosed 21 12 {47,53,127,191,211,383,421,1531}=true := by decide +kernel

theorem hc1455 : searchClosed 20 13 {47,53,127,191,211,383,421,1531,3061}=true := by decide +kernel

theorem hc1456 : searchClosed 20 13 {47,53,127,191,211,383,421,1531,3061,6121}=true := by decide +kernel

theorem hc1457 : searchClosed 20 13 {47,53,127,191,211,383,421,1531,3061,8191}=true := by decide +kernel

theorem hc1458 : searchClosed 19 14 {47,53,127,191,211,383,421,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1459 : searchClosed 19 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc1460 : searchClosed 19 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc1461 : searchClosed 19 14 {47,53,127,191,211,383,421,1531,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc1462 : searchClosed 20 13 {47,53,127,191,211,383,421,1531,3061,6121,8191}=true := close_split (k:=19) (L:=13) (P:={47,53,127,191,211,383,421,1531,3061,6121,8191}) [{47,53,127,191,211,383,421,1531,3061,6121,8191},{47,53,127,191,211,383,421,1531,3061,6121,8191,12241},{47,53,127,191,211,383,421,1531,3061,6121,8191,16381},{47,53,127,191,211,383,421,1531,3061,6121,8191,12241,16381}] (by decide +kernel) ⟨hc1458,hc1459,hc1460,hc1461,True.intro⟩

theorem hc1463 : searchClosed 21 12 {47,53,127,191,211,383,421,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,383,421,1531,3061}) [{47,53,127,191,211,383,421,1531,3061},{47,53,127,191,211,383,421,1531,3061,6121},{47,53,127,191,211,383,421,1531,3061,8191},{47,53,127,191,211,383,421,1531,3061,6121,8191}] (by decide +kernel) ⟨hc1455,hc1456,hc1457,hc1462,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
