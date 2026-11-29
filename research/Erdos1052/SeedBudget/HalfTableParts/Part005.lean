import SeedBudget.HalfTableParts.Part004

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc120 : searchClosed 24 9 {47,191,281}=true := by decide +kernel

theorem hc121 : searchClosed 24 9 {47,191,383}=true := by decide +kernel

theorem hc122 : searchClosed 24 9 {47,191,431}=true := by decide +kernel

theorem hc123 : searchClosed 24 9 {47,191,281,383}=true := by decide +kernel

theorem hc124 : searchClosed 24 9 {47,191,281,431}=true := by decide +kernel

theorem hc125 : searchClosed 24 9 {47,191,383,431}=true := by decide +kernel

theorem hc126 : searchClosed 25 8 {47,191}=true := close_split (k:=24) (L:=8) (P:={47,191}) [{47,191},{47,191,281},{47,191,383},{47,191,431},{47,191,281,383},{47,191,281,431},{47,191,383,431}] (by decide +kernel) ⟨hc119,hc120,hc121,hc122,hc123,hc124,hc125,True.intro⟩

theorem hc127 : searchClosed 26 7 {47}=true := close_split (k:=25) (L:=7) (P:={47}) [{47},{47,191}] (by decide +kernel) ⟨hc110,hc126,True.intro⟩

theorem hc128 : searchClosed 24 9 {47,71}=true := by decide +kernel

theorem hc129 : searchClosed 22 11 {47,71,281}=true := by decide +kernel

theorem hc130 : searchClosed 22 11 {47,71,281,1123}=true := by decide +kernel

theorem hc131 : searchClosed 22 11 {47,71,281,1151}=true := by decide +kernel

theorem hc132 : searchClosed 22 11 {47,71,281,1277}=true := by decide +kernel

theorem hc133 : searchClosed 22 11 {47,71,281,1123,1151}=true := by decide +kernel

theorem hc134 : searchClosed 22 11 {47,71,281,1123,1277}=true := by decide +kernel

theorem hc135 : searchClosed 23 10 {47,71,281}=true := close_split (k:=22) (L:=10) (P:={47,71,281}) [{47,71,281},{47,71,281,1123},{47,71,281,1151},{47,71,281,1277},{47,71,281,1123,1151},{47,71,281,1123,1277}] (by decide +kernel) ⟨hc129,hc130,hc131,hc132,hc133,hc134,True.intro⟩

theorem hc136 : searchClosed 24 9 {47,71,281}=true := close_split (k:=23) (L:=9) (P:={47,71,281}) [{47,71,281}] (by decide +kernel) ⟨hc135,True.intro⟩

theorem hc137 : searchClosed 23 10 {47,71,283}=true := by decide +kernel

theorem hc138 : searchClosed 23 10 {47,71,283,563}=true := by decide +kernel

theorem hc139 : searchClosed 23 10 {47,71,283,751}=true := by decide +kernel

theorem hc140 : searchClosed 23 10 {47,71,283,863}=true := by decide +kernel

theorem hc141 : searchClosed 23 10 {47,71,283,751,863}=true := by decide +kernel

theorem hc142 : searchClosed 24 9 {47,71,283}=true := close_split (k:=23) (L:=9) (P:={47,71,283}) [{47,71,283},{47,71,283,563},{47,71,283,751},{47,71,283,863},{47,71,283,751,863}] (by decide +kernel) ⟨hc137,hc138,hc139,hc140,hc141,True.intro⟩

theorem hc143 : searchClosed 23 10 {47,71,383}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
