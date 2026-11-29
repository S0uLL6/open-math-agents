import SeedBudget.HalfTableParts.Part065

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1380 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061,6121}=true := by decide +kernel

theorem hc1381 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061,8191}=true := by decide +kernel

theorem hc1382 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1383 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1384 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1385 : searchClosed 20 13 {47,53,127,191,211,383,751,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc1386 : searchClosed 21 12 {47,53,127,191,211,383,751,1531,3061}=true := close_split (k:=20) (L:=12) (P:={47,53,127,191,211,383,751,1531,3061}) [{47,53,127,191,211,383,751,1531,3061},{47,53,127,191,211,383,751,1531,3061,6007},{47,53,127,191,211,383,751,1531,3061,6121},{47,53,127,191,211,383,751,1531,3061,8191},{47,53,127,191,211,383,751,1531,3061,6007,6121},{47,53,127,191,211,383,751,1531,3061,6007,8191},{47,53,127,191,211,383,751,1531,3061,6121,8191},{47,53,127,191,211,383,751,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc1378,hc1379,hc1380,hc1381,hc1382,hc1383,hc1384,hc1385,True.intro⟩

theorem hc1387 : searchClosed 22 11 {47,53,127,191,211,383,751,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,191,211,383,751,1531}) [{47,53,127,191,211,383,751,1531},{47,53,127,191,211,383,751,1531,3061}] (by decide +kernel) ⟨hc1377,hc1386,True.intro⟩

theorem hc1388 : searchClosed 23 10 {47,53,127,191,211,383,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191,211,383,751}) [{47,53,127,191,211,383,751},{47,53,127,191,211,383,751,1531}] (by decide +kernel) ⟨hc1372,hc1387,True.intro⟩

theorem hc1389 : searchClosed 24 9 {47,53,127,191,211,383}=true := close_split (k:=23) (L:=9) (P:={47,53,127,191,211,383}) [{47,53,127,191,211,383},{47,53,127,191,211,383,751}] (by decide +kernel) ⟨hc1371,hc1388,True.intro⟩

theorem hc1390 : searchClosed 20 13 {47,53,127,191,211,421}=true := by decide +kernel

theorem hc1391 : searchClosed 20 13 {47,53,127,191,211,421,4583}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
