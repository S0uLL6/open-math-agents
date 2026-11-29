import SeedBudget.SevenTableParts.Part0491

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5616 : searchClosed 48 13 {47,53,127,191,211,281,421,761,1123}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,421,761,1123}) [{47,53,127,191,211,281,421,761,1123}] (by decide +kernel) ⟨hc5615,True.intro⟩

theorem hc5617 : searchClosed 49 12 {47,53,127,191,211,281,421,761,1123}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,421,761,1123}) [{47,53,127,191,211,281,421,761,1123}] (by decide +kernel) ⟨hc5616,True.intro⟩

theorem hc5618 : searchClosed 50 11 {47,53,127,191,211,281,421,761,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,421,761,1123}) [{47,53,127,191,211,281,421,761,1123}] (by decide +kernel) ⟨hc5617,True.intro⟩

theorem hc5619 : searchClosed 51 10 {47,53,127,191,211,281,421,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,281,421,761}) [{47,53,127,191,211,281,421,761},{47,53,127,191,211,281,421,761,1123}] (by decide +kernel) ⟨hc5557,hc5618,True.intro⟩

theorem hc5620 : searchClosed 52 9 {47,53,127,191,211,281,421}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,211,281,421}) [{47,53,127,191,211,281,421},{47,53,127,191,211,281,421,761}] (by decide +kernel) ⟨hc5551,hc5619,True.intro⟩

theorem hc5621 : searchClosed 48 13 {47,53,127,191,211,383,421}=true := by decide +kernel

theorem hc5622 : searchClosed 48 13 {47,53,127,191,211,383,421,4583}=true := by decide +kernel

theorem hc5623 : searchClosed 48 13 {47,53,127,191,211,383,421,5051}=true := by decide +kernel

theorem hc5624 : searchClosed 48 13 {47,53,127,191,211,383,421,6143}=true := by decide +kernel

theorem hc5625 : searchClosed 48 13 {47,53,127,191,211,383,421,8191}=true := by decide +kernel

theorem hc5626 : searchClosed 48 13 {47,53,127,191,211,383,421,4583,8191}=true := by decide +kernel

theorem hc5627 : searchClosed 48 13 {47,53,127,191,211,383,421,5051,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
