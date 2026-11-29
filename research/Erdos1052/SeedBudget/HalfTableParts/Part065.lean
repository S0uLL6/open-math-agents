import SeedBudget.HalfTableParts.Part064

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1368 : searchClosed 21 12 {47,53,127,191,211,383,1531}=true := by decide +kernel

theorem hc1369 : searchClosed 21 12 {47,53,127,191,211,383,1531,3061}=true := by decide +kernel

theorem hc1370 : searchClosed 22 11 {47,53,127,191,211,383,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,383,1531}) [{47,53,127,191,211,383,1531},{47,53,127,191,211,383,1531,3061}] (by decide +kernel) ⟨hc1368,hc1369,True.intro⟩

theorem hc1371 : searchClosed 23 10 {47,53,127,191,211,383}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,383}) [{47,53,127,191,211,383},{47,53,127,191,211,383,1531}] (by decide +kernel) ⟨hc1367,hc1370,True.intro⟩

theorem hc1372 : searchClosed 22 11 {47,53,127,191,211,383,751}=true := by decide +kernel

theorem hc1373 : searchClosed 20 13 {47,53,127,191,211,383,751,1531}=true := by decide +kernel

theorem hc1374 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,6007}=true := by decide +kernel

theorem hc1375 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,8191}=true := by decide +kernel

theorem hc1376 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,6007,8191}=true := by decide +kernel

theorem hc1377 : searchClosed 21 12 {47,53,127,191,211,383,751,1531}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,383,751,1531}) [{47,53,127,191,211,383,751,1531},{47,53,127,191,211,383,751,1531,6007},{47,53,127,191,211,383,751,1531,8191},{47,53,127,191,211,383,751,1531,6007,8191}] (by decide +kernel) ⟨hc1373,hc1374,hc1375,hc1376,True.intro⟩

theorem hc1378 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061}=true := by decide +kernel

theorem hc1379 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061,6007}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
