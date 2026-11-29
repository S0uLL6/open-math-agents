import SeedBudget.HalfTableParts.Part011

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc288 : searchClosed 23 10 {47,127,191,761}=true := by decide +kernel

theorem hc289 : searchClosed 23 10 {47,127,191,863}=true := by decide +kernel

theorem hc290 : searchClosed 23 10 {47,127,191,563,761}=true := by decide +kernel

theorem hc291 : searchClosed 23 10 {47,127,191,563,863}=true := by decide +kernel

theorem hc292 : searchClosed 23 10 {47,127,191,647,751}=true := by decide +kernel

theorem hc293 : searchClosed 23 10 {47,127,191,751,761}=true := by decide +kernel

theorem hc294 : searchClosed 23 10 {47,127,191,751,863}=true := by decide +kernel

theorem hc295 : searchClosed 23 10 {47,127,191,761,863}=true := by decide +kernel

theorem hc296 : searchClosed 23 10 {47,127,191,751,761,863}=true := by decide +kernel

theorem hc297 : searchClosed 24 9 {47,127,191}=true := close_split (k:=23) (L:=9) (P:={47,127,191}) [{47,127,191},{47,127,191,563},{47,127,191,647},{47,127,191,751},{47,127,191,761},{47,127,191,863},{47,127,191,563,761},{47,127,191,563,863},{47,127,191,647,751},{47,127,191,751,761},{47,127,191,751,863},{47,127,191,761,863},{47,127,191,751,761,863}] (by decide +kernel) ⟨hc284,hc285,hc286,hc287,hc288,hc289,hc290,hc291,hc292,hc293,hc294,hc295,hc296,True.intro⟩

theorem hc298 : searchClosed 22 11 {47,127,191,281,1123}=true := by decide +kernel

theorem hc299 : searchClosed 22 11 {47,127,191,281,1151}=true := by decide +kernel

theorem hc300 : searchClosed 22 11 {47,127,191,281,1123,1151}=true := by decide +kernel

theorem hc301 : searchClosed 22 11 {47,127,191,281,1123,1523}=true := by decide +kernel

theorem hc302 : searchClosed 22 11 {47,127,191,281,1151,1523}=true := by decide +kernel

theorem hc303 : searchClosed 22 11 {47,127,191,281,1123,1151,1523}=true := by decide +kernel

theorem hc304 : searchClosed 23 10 {47,127,191,281}=true := close_split (k:=22) (L:=10) (P:={47,127,191,281}) [{47,127,191,281,1123},{47,127,191,281,1151},{47,127,191,281,1123,1151},{47,127,191,281,1123,1523},{47,127,191,281,1151,1523},{47,127,191,281,1123,1151,1523}] (by decide +kernel) ⟨hc298,hc299,hc300,hc301,hc302,hc303,True.intro⟩

theorem hc305 : searchClosed 23 10 {47,127,191,281,761}=true := by decide +kernel

theorem hc306 : searchClosed 23 10 {47,127,191,281,863}=true := by decide +kernel

theorem hc307 : searchClosed 24 9 {47,127,191,281}=true := close_split (k:=23) (L:=9) (P:={47,127,191,281}) [{47,127,191,281},{47,127,191,281,761},{47,127,191,281,863}] (by decide +kernel) ⟨hc304,hc305,hc306,True.intro⟩

theorem hc308 : searchClosed 23 10 {47,127,191,383}=true := by decide +kernel

theorem hc309 : searchClosed 22 11 {47,127,191,383,563}=true := by decide +kernel

theorem hc310 : searchClosed 22 11 {47,127,191,383,563,1151}=true := by decide +kernel

theorem hc311 : searchClosed 22 11 {47,127,191,383,563,1523}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
