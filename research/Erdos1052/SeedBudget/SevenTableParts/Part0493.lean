import SeedBudget.SevenTableParts.Part0492

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5628 : searchClosed 48 13 {47,53,127,191,211,383,421,6143,8191}=true := by decide +kernel

theorem hc5629 : searchClosed 49 12 {47,53,127,191,211,383,421}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421}) [{47,53,127,191,211,383,421},{47,53,127,191,211,383,421,4583},{47,53,127,191,211,383,421,5051},{47,53,127,191,211,383,421,6143},{47,53,127,191,211,383,421,8191},{47,53,127,191,211,383,421,4583,8191},{47,53,127,191,211,383,421,5051,8191},{47,53,127,191,211,383,421,6143,8191}] (by decide +kernel) ⟨hc5621,hc5622,hc5623,hc5624,hc5625,hc5626,hc5627,hc5628,True.intro⟩

theorem hc5630 : searchClosed 48 13 {47,53,127,191,211,383,421,2297}=true := by decide +kernel

theorem hc5631 : searchClosed 48 13 {47,53,127,191,211,383,421,2297,8191}=true := by decide +kernel

theorem hc5632 : searchClosed 49 12 {47,53,127,191,211,383,421,2297}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421,2297}) [{47,53,127,191,211,383,421,2297},{47,53,127,191,211,383,421,2297,8191}] (by decide +kernel) ⟨hc5630,hc5631,True.intro⟩

theorem hc5633 : searchClosed 50 11 {47,53,127,191,211,383,421}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,421}) [{47,53,127,191,211,383,421},{47,53,127,191,211,383,421,2297}] (by decide +kernel) ⟨hc5629,hc5632,True.intro⟩

theorem hc5634 : searchClosed 48 13 {47,53,127,191,211,383,421,1523}=true := by decide +kernel

theorem hc5635 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,6091}=true := by decide +kernel

theorem hc5636 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,8191}=true := by decide +kernel

theorem hc5637 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,6091,8191}=true := by decide +kernel

theorem hc5638 : searchClosed 49 12 {47,53,127,191,211,383,421,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421,1523}) [{47,53,127,191,211,383,421,1523},{47,53,127,191,211,383,421,1523,6091},{47,53,127,191,211,383,421,1523,8191},{47,53,127,191,211,383,421,1523,6091,8191}] (by decide +kernel) ⟨hc5634,hc5635,hc5636,hc5637,True.intro⟩

theorem hc5639 : searchClosed 50 11 {47,53,127,191,211,383,421,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,421,1523}) [{47,53,127,191,211,383,421,1523}] (by decide +kernel) ⟨hc5638,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
