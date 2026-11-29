import SeedBudget.SevenTableParts.Part0469

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5364 : searchClosed 48 13 {47,53,127,191,211,421,751,761,6007,6143}=true := by decide +kernel

theorem hc5365 : searchClosed 48 13 {47,53,127,191,211,421,751,761,6007,8191}=true := by decide +kernel

theorem hc5366 : searchClosed 48 13 {47,53,127,191,211,421,751,761,6143,8191}=true := by decide +kernel

theorem hc5367 : searchClosed 48 13 {47,53,127,191,211,421,751,761,4583,6007,8191}=true := by decide +kernel

theorem hc5368 : searchClosed 48 13 {47,53,127,191,211,421,751,761,5051,6007,8191}=true := by decide +kernel

theorem hc5369 : searchClosed 48 13 {47,53,127,191,211,421,751,761,6007,6143,8191}=true := by decide +kernel

theorem hc5370 : searchClosed 49 12 {47,53,127,191,211,421,751,761}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,751,761}) [{47,53,127,191,211,421,751,761},{47,53,127,191,211,421,751,761,4583},{47,53,127,191,211,421,751,761,5051},{47,53,127,191,211,421,751,761,6007},{47,53,127,191,211,421,751,761,6143},{47,53,127,191,211,421,751,761,8191},{47,53,127,191,211,421,751,761,4583,6007},{47,53,127,191,211,421,751,761,4583,8191},{47,53,127,191,211,421,751,761,5051,6007},{47,53,127,191,211,421,751,761,5051,8191},{47,53,127,191,211,421,751,761,6007,6143},{47,53,127,191,211,421,751,761,6007,8191},{47,53,127,191,211,421,751,761,6143,8191},{47,53,127,191,211,421,751,761,4583,6007,8191},{47,53,127,191,211,421,751,761,5051,6007,8191},{47,53,127,191,211,421,751,761,6007,6143,8191}] (by decide +kernel) ⟨hc5354,hc5355,hc5356,hc5357,hc5358,hc5359,hc5360,hc5361,hc5362,hc5363,hc5364,hc5365,hc5366,hc5367,hc5368,hc5369,True.intro⟩

theorem hc5371 : searchClosed 50 11 {47,53,127,191,211,421,751,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421,751,761}) [{47,53,127,191,211,421,751,761}] (by decide +kernel) ⟨hc5370,True.intro⟩

theorem hc5372 : searchClosed 51 10 {47,53,127,191,211,421,751,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,421,751,761}) [{47,53,127,191,211,421,751,761}] (by decide +kernel) ⟨hc5371,True.intro⟩

theorem hc5373 : searchClosed 52 9 {47,53,127,191,211,421}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,211,421}) [{47,53,127,191,211,421},{47,53,127,191,211,421,563},{47,53,127,191,211,421,751},{47,53,127,191,211,421,761},{47,53,127,191,211,421,563,761},{47,53,127,191,211,421,751,761}] (by decide +kernel) ⟨hc5218,hc5249,hc5336,hc5347,hc5353,hc5372,True.intro⟩

theorem hc5374 : searchClosed 48 13 {47,53,127,191,211,281,383}=true := by decide +kernel

theorem hc5375 : searchClosed 48 13 {47,53,127,191,211,281,383,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
