import SeedBudget.HalfTableParts.Part009

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc240 : searchClosed 23 10 {47,127,751}=true := by decide +kernel

theorem hc241 : searchClosed 23 10 {47,127,761}=true := by decide +kernel

theorem hc242 : searchClosed 23 10 {47,127,863}=true := by decide +kernel

theorem hc243 : searchClosed 23 10 {47,127,971}=true := by decide +kernel

theorem hc244 : searchClosed 23 10 {47,127,563,647}=true := by decide +kernel

theorem hc245 : searchClosed 23 10 {47,127,563,761}=true := by decide +kernel

theorem hc246 : searchClosed 23 10 {47,127,563,863}=true := by decide +kernel

theorem hc247 : searchClosed 23 10 {47,127,647,751}=true := by decide +kernel

theorem hc248 : searchClosed 23 10 {47,127,647,761}=true := by decide +kernel

theorem hc249 : searchClosed 23 10 {47,127,751,761}=true := by decide +kernel

theorem hc250 : searchClosed 23 10 {47,127,751,863}=true := by decide +kernel

theorem hc251 : searchClosed 23 10 {47,127,751,971}=true := by decide +kernel

theorem hc252 : searchClosed 23 10 {47,127,761,863}=true := by decide +kernel

theorem hc253 : searchClosed 23 10 {47,127,563,761,863}=true := by decide +kernel

theorem hc254 : searchClosed 23 10 {47,127,647,751,761}=true := by decide +kernel

theorem hc255 : searchClosed 23 10 {47,127,751,761,863}=true := by decide +kernel

theorem hc256 : searchClosed 24 9 {47,127}=true := close_split (k:=23) (L:=9) (P:={47,127}) [{47,127},{47,127,563},{47,127,647},{47,127,751},{47,127,761},{47,127,863},{47,127,971},{47,127,563,647},{47,127,563,761},{47,127,563,863},{47,127,647,751},{47,127,647,761},{47,127,751,761},{47,127,751,863},{47,127,751,971},{47,127,761,863},{47,127,563,761,863},{47,127,647,751,761},{47,127,751,761,863}] (by decide +kernel) ⟨hc237,hc238,hc239,hc240,hc241,hc242,hc243,hc244,hc245,hc246,hc247,hc248,hc249,hc250,hc251,hc252,hc253,hc254,hc255,True.intro⟩

theorem hc257 : searchClosed 24 9 {47,127,281}=true := by decide +kernel

theorem hc258 : searchClosed 23 10 {47,127,383}=true := by decide +kernel

theorem hc259 : searchClosed 23 10 {47,127,383,563}=true := by decide +kernel

theorem hc260 : searchClosed 23 10 {47,127,383,647}=true := by decide +kernel

theorem hc261 : searchClosed 23 10 {47,127,383,751}=true := by decide +kernel

theorem hc262 : searchClosed 23 10 {47,127,383,761}=true := by decide +kernel

theorem hc263 : searchClosed 23 10 {47,127,383,863}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
