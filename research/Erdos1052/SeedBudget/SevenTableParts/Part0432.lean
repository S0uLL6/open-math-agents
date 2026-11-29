import SeedBudget.SevenTableParts.Part0431

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4950 : searchClosed 50 11 {47,53,127,191,211,383}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383}) [{47,53,127,191,211,383},{47,53,127,191,211,383,2297},{47,53,127,191,211,383,2531}] (by decide +kernel) ⟨hc4947,hc4948,hc4949,True.intro⟩

theorem hc4951 : searchClosed 50 11 {47,53,127,191,211,383,1523}=true := by decide +kernel

theorem hc4952 : searchClosed 49 12 {47,53,127,191,211,383,1531}=true := by decide +kernel

theorem hc4953 : searchClosed 49 12 {47,53,127,191,211,383,1531,2531}=true := by decide +kernel

theorem hc4954 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061}=true := by decide +kernel

theorem hc4955 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,4583}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
