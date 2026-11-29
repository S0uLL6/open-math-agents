import SeedBudget.SevenTableParts.Part0408

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4632 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,5051}=true := by decide +kernel

theorem hc4633 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,6143}=true := by decide +kernel

theorem hc4634 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,6737}=true := by decide +kernel

theorem hc4635 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,8191}=true := by decide +kernel

theorem hc4636 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,5051,8191}=true := by decide +kernel

theorem hc4637 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,6143,8191}=true := by decide +kernel

theorem hc4638 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,6737,8191}=true := by decide +kernel

theorem hc4639 : searchClosed 49 12 {47,53,127,211,281,383,421,1123}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1123}) [{47,53,127,211,281,383,421,1123},{47,53,127,211,281,383,421,1123,5051},{47,53,127,211,281,383,421,1123,6143},{47,53,127,211,281,383,421,1123,6737},{47,53,127,211,281,383,421,1123,8191},{47,53,127,211,281,383,421,1123,5051,8191},{47,53,127,211,281,383,421,1123,6143,8191},{47,53,127,211,281,383,421,1123,6737,8191}] (by decide +kernel) ⟨hc4631,hc4632,hc4633,hc4634,hc4635,hc4636,hc4637,hc4638,True.intro⟩

theorem hc4640 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,2297}=true := by decide +kernel

theorem hc4641 : searchClosed 48 13 {47,53,127,211,281,383,421,1123,2297,8191}=true := by decide +kernel

theorem hc4642 : searchClosed 49 12 {47,53,127,211,281,383,421,1123,2297}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1123,2297}) [{47,53,127,211,281,383,421,1123,2297},{47,53,127,211,281,383,421,1123,2297,8191}] (by decide +kernel) ⟨hc4640,hc4641,True.intro⟩

theorem hc4643 : searchClosed 50 11 {47,53,127,211,281,383,421,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,421,1123}) [{47,53,127,211,281,383,421,1123},{47,53,127,211,281,383,421,1123,2297}] (by decide +kernel) ⟨hc4639,hc4642,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
