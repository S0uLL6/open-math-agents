import SeedBudget.SevenTableParts.Part0050

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc984 : searchClosed 49 12 {47,71,127,191,383,563,1531}=true := by decide +kernel

theorem hc985 : searchClosed 49 12 {47,71,127,191,383,563,1531,2251}=true := by decide +kernel

theorem hc986 : searchClosed 49 12 {47,71,127,191,383,563,1531,3061}=true := by decide +kernel

theorem hc987 : searchClosed 49 12 {47,71,127,191,383,563,1531,3407}=true := by decide +kernel

theorem hc988 : searchClosed 49 12 {47,71,127,191,383,563,1531,2251,3061}=true := by decide +kernel

theorem hc989 : searchClosed 49 12 {47,71,127,191,383,563,1531,2251,3407}=true := by decide +kernel

theorem hc990 : searchClosed 49 12 {47,71,127,191,383,563,1531,3061,3407}=true := by decide +kernel

theorem hc991 : searchClosed 49 12 {47,71,127,191,383,563,1531,2251,3061,3407}=true := by decide +kernel

theorem hc992 : searchClosed 50 11 {47,71,127,191,383,563,1531}=true := close_split (k:=49) (L:=11) (P:={47,71,127,191,383,563,1531}) [{47,71,127,191,383,563,1531},{47,71,127,191,383,563,1531,2251},{47,71,127,191,383,563,1531,3061},{47,71,127,191,383,563,1531,3407},{47,71,127,191,383,563,1531,2251,3061},{47,71,127,191,383,563,1531,2251,3407},{47,71,127,191,383,563,1531,3061,3407},{47,71,127,191,383,563,1531,2251,3061,3407}] (by decide +kernel) ⟨hc984,hc985,hc986,hc987,hc988,hc989,hc990,hc991,True.intro⟩

theorem hc993 : searchClosed 50 11 {47,71,127,191,383,563,1523,1531}=true := by decide +kernel

theorem hc994 : searchClosed 51 10 {47,71,127,191,383,563}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,383,563}) [{47,71,127,191,383,563},{47,71,127,191,383,563,1523},{47,71,127,191,383,563,1531},{47,71,127,191,383,563,1523,1531}] (by decide +kernel) ⟨hc982,hc983,hc992,hc993,True.intro⟩

theorem hc995 : searchClosed 50 11 {47,71,127,191,383,751}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
