import SeedBudget.SevenTableParts.Part0494

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5646 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,5051,8191}=true := by decide +kernel

theorem hc5647 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,6143,8191}=true := by decide +kernel

theorem hc5648 : searchClosed 49 12 {47,53,127,191,211,383,421,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421,1531}) [{47,53,127,191,211,383,421,1531},{47,53,127,191,211,383,421,1531,4583},{47,53,127,191,211,383,421,1531,5051},{47,53,127,191,211,383,421,1531,6143},{47,53,127,191,211,383,421,1531,8191},{47,53,127,191,211,383,421,1531,4583,8191},{47,53,127,191,211,383,421,1531,5051,8191},{47,53,127,191,211,383,421,1531,6143,8191}] (by decide +kernel) ⟨hc5640,hc5641,hc5642,hc5643,hc5644,hc5645,hc5646,hc5647,True.intro⟩

theorem hc5649 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061}=true := by decide +kernel

theorem hc5650 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,4583}=true := by decide +kernel

theorem hc5651 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,5051}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
