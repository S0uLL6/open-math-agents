import SeedBudget.HalfTableParts.Part014

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc360 : searchClosed 26 7 {47,71,107}=true := close_split (k:=25) (L:=7) (P:={47,71,107}) [{47,71,107}] (by decide +kernel) ⟨hc359,True.intro⟩

theorem hc361 : searchClosed 22 11 {47,71,127}=true := by decide +kernel

theorem hc362 : searchClosed 22 11 {47,71,127,1151}=true := by decide +kernel

theorem hc363 : searchClosed 22 11 {47,71,127,1277}=true := by decide +kernel

theorem hc364 : searchClosed 22 11 {47,71,127,1523}=true := by decide +kernel

theorem hc365 : searchClosed 22 11 {47,71,127,1151,1523}=true := by decide +kernel

theorem hc366 : searchClosed 22 11 {47,71,127,1277,1523}=true := by decide +kernel

theorem hc367 : searchClosed 23 10 {47,71,127}=true := close_split (k:=22) (L:=10) (P:={47,71,127}) [{47,71,127},{47,71,127,1151},{47,71,127,1277},{47,71,127,1523},{47,71,127,1151,1523},{47,71,127,1277,1523}] (by decide +kernel) ⟨hc361,hc362,hc363,hc364,hc365,hc366,True.intro⟩

theorem hc368 : searchClosed 23 10 {47,71,127,563}=true := by decide +kernel

theorem hc369 : searchClosed 22 11 {47,71,127,751}=true := by decide +kernel

theorem hc370 : searchClosed 22 11 {47,71,127,751,1151}=true := by decide +kernel

theorem hc371 : searchClosed 22 11 {47,71,127,751,1277}=true := by decide +kernel

theorem hc372 : searchClosed 22 11 {47,71,127,751,1523}=true := by decide +kernel

theorem hc373 : searchClosed 22 11 {47,71,127,751,1151,1523}=true := by decide +kernel

theorem hc374 : searchClosed 22 11 {47,71,127,751,1277,1523}=true := by decide +kernel

theorem hc375 : searchClosed 23 10 {47,71,127,751}=true := close_split (k:=22) (L:=10) (P:={47,71,127,751}) [{47,71,127,751},{47,71,127,751,1151},{47,71,127,751,1277},{47,71,127,751,1523},{47,71,127,751,1151,1523},{47,71,127,751,1277,1523}] (by decide +kernel) ⟨hc369,hc370,hc371,hc372,hc373,hc374,True.intro⟩

theorem hc376 : searchClosed 23 10 {47,71,127,761}=true := by decide +kernel

theorem hc377 : searchClosed 23 10 {47,71,127,863}=true := by decide +kernel

theorem hc378 : searchClosed 23 10 {47,71,127,563,761}=true := by decide +kernel

theorem hc379 : searchClosed 23 10 {47,71,127,751,761}=true := by decide +kernel

theorem hc380 : searchClosed 23 10 {47,71,127,751,863}=true := by decide +kernel

theorem hc381 : searchClosed 24 9 {47,71,127}=true := close_split (k:=23) (L:=9) (P:={47,71,127}) [{47,71,127},{47,71,127,563},{47,71,127,751},{47,71,127,761},{47,71,127,863},{47,71,127,563,761},{47,71,127,751,761},{47,71,127,751,863}] (by decide +kernel) ⟨hc367,hc368,hc375,hc376,hc377,hc378,hc379,hc380,True.intro⟩

theorem hc382 : searchClosed 22 11 {47,71,127,281}=true := by decide +kernel

theorem hc383 : searchClosed 22 11 {47,71,127,281,1123}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
