import SeedBudget.HalfTableParts.Part067

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1416 : searchClosed 20 13 {47,53,127,191,211,421,751,6007,6143}=true := by decide +kernel

theorem hc1417 : searchClosed 20 13 {47,53,127,191,211,421,751,6007,8191}=true := by decide +kernel

theorem hc1418 : searchClosed 20 13 {47,53,127,191,211,421,751,6143,8191}=true := by decide +kernel

theorem hc1419 : searchClosed 20 13 {47,53,127,191,211,421,751,4583,6007,8191}=true := by decide +kernel

theorem hc1420 : searchClosed 20 13 {47,53,127,191,211,421,751,5051,6007,8191}=true := by decide +kernel

theorem hc1421 : searchClosed 20 13 {47,53,127,191,211,421,751,6007,6143,8191}=true := by decide +kernel

theorem hc1422 : searchClosed 21 12 {47,53,127,191,211,421,751}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,421,751}) [{47,53,127,191,211,421,751},{47,53,127,191,211,421,751,4583},{47,53,127,191,211,421,751,5051},{47,53,127,191,211,421,751,6007},{47,53,127,191,211,421,751,6143},{47,53,127,191,211,421,751,8191},{47,53,127,191,211,421,751,4583,6007},{47,53,127,191,211,421,751,4583,8191},{47,53,127,191,211,421,751,5051,6007},{47,53,127,191,211,421,751,5051,8191},{47,53,127,191,211,421,751,6007,6143},{47,53,127,191,211,421,751,6007,8191},{47,53,127,191,211,421,751,6143,8191},{47,53,127,191,211,421,751,4583,6007,8191},{47,53,127,191,211,421,751,5051,6007,8191},{47,53,127,191,211,421,751,6007,6143,8191}] (by decide +kernel) ⟨hc1406,hc1407,hc1408,hc1409,hc1410,hc1411,hc1412,hc1413,hc1414,hc1415,hc1416,hc1417,hc1418,hc1419,hc1420,hc1421,True.intro⟩

theorem hc1423 : searchClosed 22 11 {47,53,127,191,211,421,751}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,421,751}) [{47,53,127,191,211,421,751}] (by decide +kernel) ⟨hc1422,True.intro⟩

theorem hc1424 : searchClosed 20 13 {47,53,127,191,211,421,751,1523}=true := by decide +kernel

theorem hc1425 : searchClosed 20 13 {47,53,127,191,211,421,751,1523,6007}=true := by decide +kernel

theorem hc1426 : searchClosed 20 13 {47,53,127,191,211,421,751,1523,6091}=true := by decide +kernel

theorem hc1427 : searchClosed 20 13 {47,53,127,191,211,421,751,1523,8191}=true := by decide +kernel

theorem hc1428 : searchClosed 20 13 {47,53,127,191,211,421,751,1523,6007,6091}=true := by decide +kernel

theorem hc1429 : searchClosed 20 13 {47,53,127,191,211,421,751,1523,6007,8191}=true := by decide +kernel

theorem hc1430 : searchClosed 20 13 {47,53,127,191,211,421,751,1523,6091,8191}=true := by decide +kernel

theorem hc1431 : searchClosed 20 13 {47,53,127,191,211,421,751,1523,6007,6091,8191}=true := by decide +kernel

theorem hc1432 : searchClosed 21 12 {47,53,127,191,211,421,751,1523}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,421,751,1523}) [{47,53,127,191,211,421,751,1523},{47,53,127,191,211,421,751,1523,6007},{47,53,127,191,211,421,751,1523,6091},{47,53,127,191,211,421,751,1523,8191},{47,53,127,191,211,421,751,1523,6007,6091},{47,53,127,191,211,421,751,1523,6007,8191},{47,53,127,191,211,421,751,1523,6091,8191},{47,53,127,191,211,421,751,1523,6007,6091,8191}] (by decide +kernel) ⟨hc1424,hc1425,hc1426,hc1427,hc1428,hc1429,hc1430,hc1431,True.intro⟩

theorem hc1433 : searchClosed 22 11 {47,53,127,191,211,421,751,1523}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,421,751,1523}) [{47,53,127,191,211,421,751,1523}] (by decide +kernel) ⟨hc1432,True.intro⟩

theorem hc1434 : searchClosed 23 10 {47,53,127,191,211,421,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,421,751}) [{47,53,127,191,211,421,751},{47,53,127,191,211,421,751,1523}] (by decide +kernel) ⟨hc1423,hc1433,True.intro⟩

theorem hc1435 : searchClosed 23 10 {47,53,127,191,211,421,761}=true := by decide +kernel

theorem hc1436 : searchClosed 20 13 {47,53,127,191,211,421,751,761}=true := by decide +kernel

theorem hc1437 : searchClosed 20 13 {47,53,127,191,211,421,751,761,6007}=true := by decide +kernel

theorem hc1438 : searchClosed 20 13 {47,53,127,191,211,421,751,761,8191}=true := by decide +kernel

theorem hc1439 : searchClosed 20 13 {47,53,127,191,211,421,751,761,6007,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
