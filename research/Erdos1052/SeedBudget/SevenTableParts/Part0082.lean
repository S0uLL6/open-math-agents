import SeedBudget.SevenTableParts.Part0081

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1404 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061,6121}=true := by decide +kernel

theorem hc1405 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061,8191}=true := by decide +kernel

theorem hc1406 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc1407 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc1408 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc1409 : searchClosed 48 13 {47,71,107,127,283,383,751,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc1410 : searchClosed 49 12 {47,71,107,127,283,383,751,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,71,107,127,283,383,751,1531,3061}) [{47,71,107,127,283,383,751,1531,3061},{47,71,107,127,283,383,751,1531,3061,6007},{47,71,107,127,283,383,751,1531,3061,6121},{47,71,107,127,283,383,751,1531,3061,8191},{47,71,107,127,283,383,751,1531,3061,6007,6121},{47,71,107,127,283,383,751,1531,3061,6007,8191},{47,71,107,127,283,383,751,1531,3061,6121,8191},{47,71,107,127,283,383,751,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc1402,hc1403,hc1404,hc1405,hc1406,hc1407,hc1408,hc1409,True.intro⟩

theorem hc1411 : searchClosed 50 11 {47,71,107,127,283,383,751,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,107,127,283,383,751,1531}) [{47,71,107,127,283,383,751,1531},{47,71,107,127,283,383,751,1531,3061}] (by decide +kernel) ⟨hc1401,hc1410,True.intro⟩

theorem hc1412 : searchClosed 51 10 {47,71,107,127,283,383,751}=true := close_split (k:=50) (L:=10) (P:={47,71,107,127,283,383,751}) [{47,71,107,127,283,383,751},{47,71,107,127,283,383,751,1531}] (by decide +kernel) ⟨hc1400,hc1411,True.intro⟩

theorem hc1413 : searchClosed 52 9 {47,71,107,127,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,107,127,283,383}) [{47,71,107,127,283,383},{47,71,107,127,283,383,751}] (by decide +kernel) ⟨hc1399,hc1412,True.intro⟩

theorem hc1414 : searchClosed 53 8 {47,71,107,127}=true := close_split (k:=52) (L:=8) (P:={47,71,107,127}) [{47,71,107,127},{47,71,107,127,281},{47,71,107,127,283},{47,71,107,127,383},{47,71,107,127,281,283},{47,71,107,127,283,383}] (by decide +kernel) ⟨hc1370,hc1371,hc1387,hc1390,hc1394,hc1413,True.intro⟩

theorem hc1415 : searchClosed 51 10 {47,71,107,127,191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
