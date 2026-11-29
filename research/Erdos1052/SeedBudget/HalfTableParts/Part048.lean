import SeedBudget.HalfTableParts.Part047

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc984 : searchClosed 22 11 {47,53,127,383,1523}=true := by decide +kernel

theorem hc985 : searchClosed 22 11 {47,53,127,383,1531}=true := by decide +kernel

theorem hc986 : searchClosed 22 11 {47,53,127,383,1523,1531}=true := by decide +kernel

theorem hc987 : searchClosed 23 10 {47,53,127,383}=true := close_split (k:=22) (L:=10) (P:={47,53,127,383}) [{47,53,127,383},{47,53,127,383,1523},{47,53,127,383,1531},{47,53,127,383,1523,1531}] (by decide +kernel) ⟨hc983,hc984,hc985,hc986,True.intro⟩

theorem hc988 : searchClosed 22 11 {47,53,127,383,563}=true := by decide +kernel

theorem hc989 : searchClosed 21 12 {47,53,127,383,563,1531}=true := by decide +kernel

theorem hc990 : searchClosed 21 12 {47,53,127,383,563,1531,2251}=true := by decide +kernel

theorem hc991 : searchClosed 21 12 {47,53,127,383,563,1531,3061}=true := by decide +kernel

theorem hc992 : searchClosed 21 12 {47,53,127,383,563,1531,3391}=true := by decide +kernel

theorem hc993 : searchClosed 21 12 {47,53,127,383,563,1531,2251,3061}=true := by decide +kernel

theorem hc994 : searchClosed 21 12 {47,53,127,383,563,1531,2251,3391}=true := by decide +kernel

theorem hc995 : searchClosed 21 12 {47,53,127,383,563,1531,3061,3391}=true := by decide +kernel

theorem hc996 : searchClosed 21 12 {47,53,127,383,563,1531,2251,3061,3391}=true := by decide +kernel

theorem hc997 : searchClosed 22 11 {47,53,127,383,563,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,383,563,1531}) [{47,53,127,383,563,1531},{47,53,127,383,563,1531,2251},{47,53,127,383,563,1531,3061},{47,53,127,383,563,1531,3391},{47,53,127,383,563,1531,2251,3061},{47,53,127,383,563,1531,2251,3391},{47,53,127,383,563,1531,3061,3391},{47,53,127,383,563,1531,2251,3061,3391}] (by decide +kernel) ⟨hc989,hc990,hc991,hc992,hc993,hc994,hc995,hc996,True.intro⟩

theorem hc998 : searchClosed 23 10 {47,53,127,383,563}=true := close_split (k:=22) (L:=10) (P:={47,53,127,383,563}) [{47,53,127,383,563},{47,53,127,383,563,1531}] (by decide +kernel) ⟨hc988,hc997,True.intro⟩

theorem hc999 : searchClosed 22 11 {47,53,127,383,751}=true := by decide +kernel

theorem hc1000 : searchClosed 22 11 {47,53,127,383,751,1523}=true := by decide +kernel

theorem hc1001 : searchClosed 21 12 {47,53,127,383,751,1531}=true := by decide +kernel

theorem hc1002 : searchClosed 21 12 {47,53,127,383,751,1531,2543}=true := by decide +kernel

theorem hc1003 : searchClosed 21 12 {47,53,127,383,751,1531,3061}=true := by decide +kernel

theorem hc1004 : searchClosed 21 12 {47,53,127,383,751,1531,3391}=true := by decide +kernel

theorem hc1005 : searchClosed 21 12 {47,53,127,383,751,1531,2543,3061}=true := by decide +kernel

theorem hc1006 : searchClosed 21 12 {47,53,127,383,751,1531,3061,3391}=true := by decide +kernel

theorem hc1007 : searchClosed 22 11 {47,53,127,383,751,1531}=true := close_split (k:=21) (L:=11) (P:={47,53,127,383,751,1531}) [{47,53,127,383,751,1531},{47,53,127,383,751,1531,2543},{47,53,127,383,751,1531,3061},{47,53,127,383,751,1531,3391},{47,53,127,383,751,1531,2543,3061},{47,53,127,383,751,1531,3061,3391}] (by decide +kernel) ⟨hc1001,hc1002,hc1003,hc1004,hc1005,hc1006,True.intro⟩
end HalfForest
end Erdos1052SeedBudget
