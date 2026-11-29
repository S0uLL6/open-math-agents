import SeedBudget.SevenTableParts.Part0434

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4980 : searchClosed 51 10 {47,53,127,191,211,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,383}) [{47,53,127,191,211,383},{47,53,127,191,211,383,1523},{47,53,127,191,211,383,1531},{47,53,127,191,211,383,1523,1531}] (by decide +kernel) ⟨hc4950,hc4951,hc4968,hc4979,True.intro⟩

theorem hc4981 : searchClosed 48 13 {47,53,127,191,211,383,563}=true := by decide +kernel

theorem hc4982 : searchClosed 48 13 {47,53,127,191,211,383,563,8191}=true := by decide +kernel

theorem hc4983 : searchClosed 49 12 {47,53,127,191,211,383,563}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,563}) [{47,53,127,191,211,383,563},{47,53,127,191,211,383,563,8191}] (by decide +kernel) ⟨hc4981,hc4982,True.intro⟩

theorem hc4984 : searchClosed 49 12 {47,53,127,191,211,383,563,2251}=true := by decide +kernel

theorem hc4985 : searchClosed 50 11 {47,53,127,191,211,383,563}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,563}) [{47,53,127,191,211,383,563},{47,53,127,191,211,383,563,2251}] (by decide +kernel) ⟨hc4983,hc4984,True.intro⟩

theorem hc4986 : searchClosed 48 13 {47,53,127,191,211,383,563,1531}=true := by decide +kernel

theorem hc4987 : searchClosed 48 13 {47,53,127,191,211,383,563,1531,8191}=true := by decide +kernel

theorem hc4988 : searchClosed 49 12 {47,53,127,191,211,383,563,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,563,1531}) [{47,53,127,191,211,383,563,1531},{47,53,127,191,211,383,563,1531,8191}] (by decide +kernel) ⟨hc4986,hc4987,True.intro⟩

theorem hc4989 : searchClosed 49 12 {47,53,127,191,211,383,563,1531,2251}=true := by decide +kernel

theorem hc4990 : searchClosed 48 13 {47,53,127,191,211,383,563,1531,3061}=true := by decide +kernel

theorem hc4991 : searchClosed 48 13 {47,53,127,191,211,383,563,1531,3061,6121}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
