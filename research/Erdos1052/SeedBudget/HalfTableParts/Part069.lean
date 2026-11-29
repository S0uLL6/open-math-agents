import SeedBudget.HalfTableParts.Part068

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1440 : searchClosed 21 12 {47,53,127,191,211,421,751,761}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,421,751,761}) [{47,53,127,191,211,421,751,761},{47,53,127,191,211,421,751,761,6007},{47,53,127,191,211,421,751,761,8191},{47,53,127,191,211,421,751,761,6007,8191}] (by decide +kernel) ⟨hc1436,hc1437,hc1438,hc1439,True.intro⟩

theorem hc1441 : searchClosed 22 11 {47,53,127,191,211,421,751,761}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,421,751,761}) [{47,53,127,191,211,421,751,761}] (by decide +kernel) ⟨hc1440,True.intro⟩

theorem hc1442 : searchClosed 23 10 {47,53,127,191,211,421,751,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,421,751,761}) [{47,53,127,191,211,421,751,761}] (by decide +kernel) ⟨hc1441,True.intro⟩

theorem hc1443 : searchClosed 24 9 {47,53,127,191,211,421}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421},{47,53,127,191,211,421,563},{47,53,127,191,211,421,751},{47,53,127,191,211,421,761},{47,53,127,191,211,421,751,761}] (by decide +kernel) ⟨hc1401,hc1405,hc1434,hc1435,hc1442,True.intro⟩

theorem hc1444 : searchClosed 21 12 {47,53,127,191,211,281,421}=true := by decide +kernel

theorem hc1445 : searchClosed 22 11 {47,53,127,191,211,281,421}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,281,421}) [{47,53,127,191,211,281,421}] (by decide +kernel) ⟨hc1444,True.intro⟩

theorem hc1446 : searchClosed 20 13 {47,53,127,191,211,281,421,1123}=true := by decide +kernel

theorem hc1447 : searchClosed 20 13 {47,53,127,191,211,281,421,1123,8191}=true := by decide +kernel

theorem hc1448 : searchClosed 21 12 {47,53,127,191,211,281,421,1123}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,281,421,1123}) [{47,53,127,191,211,281,421,1123},{47,53,127,191,211,281,421,1123,8191}] (by decide +kernel) ⟨hc1446,hc1447,True.intro⟩

theorem hc1449 : searchClosed 22 11 {47,53,127,191,211,281,421,1123}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,281,421,1123}) [{47,53,127,191,211,281,421,1123}] (by decide +kernel) ⟨hc1448,True.intro⟩

theorem hc1450 : searchClosed 23 10 {47,53,127,191,211,281,421}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,281,421}) [{47,53,127,191,211,281,421},{47,53,127,191,211,281,421,1123}] (by decide +kernel) ⟨hc1445,hc1449,True.intro⟩

theorem hc1451 : searchClosed 24 9 {47,53,127,191,211,281,421}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,211,281,421}) [{47,53,127,191,211,281,421}] (by decide +kernel) ⟨hc1450,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
