import SeedBudget.HalfTableParts.Part008

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc216 : searchClosed 23 10 {47,107}=true := by decide +kernel

theorem hc217 : searchClosed 23 10 {47,107,563}=true := by decide +kernel

theorem hc218 : searchClosed 23 10 {47,107,641}=true := by decide +kernel

theorem hc219 : searchClosed 23 10 {47,107,751}=true := by decide +kernel

theorem hc220 : searchClosed 23 10 {47,107,563,641}=true := by decide +kernel

theorem hc221 : searchClosed 23 10 {47,107,641,751}=true := by decide +kernel

theorem hc222 : searchClosed 24 9 {47,107}=true := close_split (k:=23) (L:=9) (P:={47,107}) [{47,107},{47,107,563},{47,107,641},{47,107,751},{47,107,563,641},{47,107,641,751}] (by decide +kernel) ⟨hc216,hc217,hc218,hc219,hc220,hc221,True.intro⟩

theorem hc223 : searchClosed 24 9 {47,107,281}=true := by decide +kernel

theorem hc224 : searchClosed 24 9 {47,107,383}=true := by decide +kernel

theorem hc225 : searchClosed 24 9 {47,107,281,383}=true := by decide +kernel

theorem hc226 : searchClosed 25 8 {47,107}=true := close_split (k:=24) (L:=8) (P:={47,107}) [{47,107},{47,107,281},{47,107,383},{47,107,281,383}] (by decide +kernel) ⟨hc222,hc223,hc224,hc225,True.intro⟩

theorem hc227 : searchClosed 23 10 {47,107,191}=true := by decide +kernel

theorem hc228 : searchClosed 23 10 {47,107,191,563}=true := by decide +kernel

theorem hc229 : searchClosed 23 10 {47,107,191,641}=true := by decide +kernel

theorem hc230 : searchClosed 23 10 {47,107,191,751}=true := by decide +kernel

theorem hc231 : searchClosed 23 10 {47,107,191,641,751}=true := by decide +kernel

theorem hc232 : searchClosed 24 9 {47,107,191}=true := close_split (k:=23) (L:=9) (P:={47,107,191}) [{47,107,191},{47,107,191,563},{47,107,191,641},{47,107,191,751},{47,107,191,641,751}] (by decide +kernel) ⟨hc227,hc228,hc229,hc230,hc231,True.intro⟩

theorem hc233 : searchClosed 24 9 {47,107,191,281}=true := by decide +kernel

theorem hc234 : searchClosed 24 9 {47,107,191,383}=true := by decide +kernel

theorem hc235 : searchClosed 25 8 {47,107,191}=true := close_split (k:=24) (L:=8) (P:={47,107,191}) [{47,107,191},{47,107,191,281},{47,107,191,383}] (by decide +kernel) ⟨hc232,hc233,hc234,True.intro⟩

theorem hc236 : searchClosed 26 7 {47,107}=true := close_split (k:=25) (L:=7) (P:={47,107}) [{47,107},{47,107,191}] (by decide +kernel) ⟨hc226,hc235,True.intro⟩

theorem hc237 : searchClosed 23 10 {47,127}=true := by decide +kernel

theorem hc238 : searchClosed 23 10 {47,127,563}=true := by decide +kernel

theorem hc239 : searchClosed 23 10 {47,127,647}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
