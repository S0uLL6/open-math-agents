import SeedBudget.SevenTableParts.Part0468

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5352 : searchClosed 50 11 {47,53,127,191,211,421,563,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421,563,761}) [{47,53,127,191,211,421,563,761},{47,53,127,191,211,421,563,761,2251}] (by decide +kernel) ⟨hc5350,hc5351,True.intro⟩

theorem hc5353 : searchClosed 51 10 {47,53,127,191,211,421,563,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,421,563,761}) [{47,53,127,191,211,421,563,761}] (by decide +kernel) ⟨hc5352,True.intro⟩

theorem hc5354 : searchClosed 48 13 {47,53,127,191,211,421,751,761}=true := by decide +kernel

theorem hc5355 : searchClosed 48 13 {47,53,127,191,211,421,751,761,4583}=true := by decide +kernel

theorem hc5356 : searchClosed 48 13 {47,53,127,191,211,421,751,761,5051}=true := by decide +kernel

theorem hc5357 : searchClosed 48 13 {47,53,127,191,211,421,751,761,6007}=true := by decide +kernel

theorem hc5358 : searchClosed 48 13 {47,53,127,191,211,421,751,761,6143}=true := by decide +kernel

theorem hc5359 : searchClosed 48 13 {47,53,127,191,211,421,751,761,8191}=true := by decide +kernel

theorem hc5360 : searchClosed 48 13 {47,53,127,191,211,421,751,761,4583,6007}=true := by decide +kernel

theorem hc5361 : searchClosed 48 13 {47,53,127,191,211,421,751,761,4583,8191}=true := by decide +kernel

theorem hc5362 : searchClosed 48 13 {47,53,127,191,211,421,751,761,5051,6007}=true := by decide +kernel

theorem hc5363 : searchClosed 48 13 {47,53,127,191,211,421,751,761,5051,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
