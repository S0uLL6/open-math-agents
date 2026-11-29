import SeedBudget.HalfTableParts.Part066

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1392 : searchClosed 20 13 {47,53,127,191,211,421,5051}=true := by decide +kernel

theorem hc1393 : searchClosed 20 13 {47,53,127,191,211,421,6143}=true := by decide +kernel

theorem hc1394 : searchClosed 20 13 {47,53,127,191,211,421,8191}=true := by decide +kernel

theorem hc1395 : searchClosed 20 13 {47,53,127,191,211,421,4583,8191}=true := by decide +kernel

theorem hc1396 : searchClosed 20 13 {47,53,127,191,211,421,5051,8191}=true := by decide +kernel

theorem hc1397 : searchClosed 20 13 {47,53,127,191,211,421,6143,8191}=true := by decide +kernel

theorem hc1398 : searchClosed 21 12 {47,53,127,191,211,421}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421},{47,53,127,191,211,421,4583},{47,53,127,191,211,421,5051},{47,53,127,191,211,421,6143},{47,53,127,191,211,421,8191},{47,53,127,191,211,421,4583,8191},{47,53,127,191,211,421,5051,8191},{47,53,127,191,211,421,6143,8191}] (by decide +kernel) ⟨hc1390,hc1391,hc1392,hc1393,hc1394,hc1395,hc1396,hc1397,True.intro⟩

theorem hc1399 : searchClosed 22 11 {47,53,127,191,211,421}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421}] (by decide +kernel) ⟨hc1398,True.intro⟩

theorem hc1400 : searchClosed 22 11 {47,53,127,191,211,421,1523}=true := by decide +kernel

theorem hc1401 : searchClosed 23 10 {47,53,127,191,211,421}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421},{47,53,127,191,211,421,1523}] (by decide +kernel) ⟨hc1399,hc1400,True.intro⟩

theorem hc1402 : searchClosed 21 12 {47,53,127,191,211,421,563}=true := by decide +kernel

theorem hc1403 : searchClosed 21 12 {47,53,127,191,211,421,563,2251}=true := by decide +kernel

theorem hc1404 : searchClosed 22 11 {47,53,127,191,211,421,563}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,421,563}) [{47,53,127,191,211,421,563},{47,53,127,191,211,421,563,2251}] (by decide +kernel) ⟨hc1402,hc1403,True.intro⟩

theorem hc1405 : searchClosed 23 10 {47,53,127,191,211,421,563}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,421,563}) [{47,53,127,191,211,421,563}] (by decide +kernel) ⟨hc1404,True.intro⟩

theorem hc1406 : searchClosed 20 13 {47,53,127,191,211,421,751}=true := by decide +kernel

theorem hc1407 : searchClosed 20 13 {47,53,127,191,211,421,751,4583}=true := by decide +kernel

theorem hc1408 : searchClosed 20 13 {47,53,127,191,211,421,751,5051}=true := by decide +kernel

theorem hc1409 : searchClosed 20 13 {47,53,127,191,211,421,751,6007}=true := by decide +kernel

theorem hc1410 : searchClosed 20 13 {47,53,127,191,211,421,751,6143}=true := by decide +kernel

theorem hc1411 : searchClosed 20 13 {47,53,127,191,211,421,751,8191}=true := by decide +kernel

theorem hc1412 : searchClosed 20 13 {47,53,127,191,211,421,751,4583,6007}=true := by decide +kernel

theorem hc1413 : searchClosed 20 13 {47,53,127,191,211,421,751,4583,8191}=true := by decide +kernel

theorem hc1414 : searchClosed 20 13 {47,53,127,191,211,421,751,5051,6007}=true := by decide +kernel

theorem hc1415 : searchClosed 20 13 {47,53,127,191,211,421,751,5051,8191}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
