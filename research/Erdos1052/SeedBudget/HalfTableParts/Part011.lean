import SeedBudget.HalfTableParts.Part010

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc264 : searchClosed 23 10 {47,127,383,563,761}=true := by decide +kernel

theorem hc265 : searchClosed 23 10 {47,127,383,563,863}=true := by decide +kernel

theorem hc266 : searchClosed 23 10 {47,127,383,647,751}=true := by decide +kernel

theorem hc267 : searchClosed 23 10 {47,127,383,751,761}=true := by decide +kernel

theorem hc268 : searchClosed 23 10 {47,127,383,751,863}=true := by decide +kernel

theorem hc269 : searchClosed 23 10 {47,127,383,761,863}=true := by decide +kernel

theorem hc270 : searchClosed 23 10 {47,127,383,751,761,863}=true := by decide +kernel

theorem hc271 : searchClosed 24 9 {47,127,383}=true := close_split (k:=23) (L:=9) (P:={47,127,383}) [{47,127,383},{47,127,383,563},{47,127,383,647},{47,127,383,751},{47,127,383,761},{47,127,383,863},{47,127,383,563,761},{47,127,383,563,863},{47,127,383,647,751},{47,127,383,751,761},{47,127,383,751,863},{47,127,383,761,863},{47,127,383,751,761,863}] (by decide +kernel) ⟨hc258,hc259,hc260,hc261,hc262,hc263,hc264,hc265,hc266,hc267,hc268,hc269,hc270,True.intro⟩

theorem hc272 : searchClosed 23 10 {47,127,431}=true := by decide +kernel

theorem hc273 : searchClosed 23 10 {47,127,431,563}=true := by decide +kernel

theorem hc274 : searchClosed 23 10 {47,127,431,751}=true := by decide +kernel

theorem hc275 : searchClosed 23 10 {47,127,431,761}=true := by decide +kernel

theorem hc276 : searchClosed 23 10 {47,127,431,563,761}=true := by decide +kernel

theorem hc277 : searchClosed 23 10 {47,127,431,751,761}=true := by decide +kernel

theorem hc278 : searchClosed 24 9 {47,127,431}=true := close_split (k:=23) (L:=9) (P:={47,127,431}) [{47,127,431},{47,127,431,563},{47,127,431,751},{47,127,431,761},{47,127,431,563,761},{47,127,431,751,761}] (by decide +kernel) ⟨hc272,hc273,hc274,hc275,hc276,hc277,True.intro⟩

theorem hc279 : searchClosed 24 9 {47,127,281,383}=true := by decide +kernel

theorem hc280 : searchClosed 24 9 {47,127,281,431}=true := by decide +kernel

theorem hc281 : searchClosed 24 9 {47,127,383,431}=true := by decide +kernel

theorem hc282 : searchClosed 24 9 {47,127,281,383,431}=true := by decide +kernel

theorem hc283 : searchClosed 25 8 {47,127}=true := close_split (k:=24) (L:=8) (P:={47,127}) [{47,127},{47,127,281},{47,127,383},{47,127,431},{47,127,281,383},{47,127,281,431},{47,127,383,431},{47,127,281,383,431}] (by decide +kernel) ⟨hc256,hc257,hc271,hc278,hc279,hc280,hc281,hc282,True.intro⟩

theorem hc284 : searchClosed 23 10 {47,127,191}=true := by decide +kernel

theorem hc285 : searchClosed 23 10 {47,127,191,563}=true := by decide +kernel

theorem hc286 : searchClosed 23 10 {47,127,191,647}=true := by decide +kernel

theorem hc287 : searchClosed 23 10 {47,127,191,751}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
