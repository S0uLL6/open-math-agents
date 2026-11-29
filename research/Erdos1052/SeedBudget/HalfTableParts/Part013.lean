import SeedBudget.HalfTableParts.Part012

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc312 : searchClosed 22 11 {47,127,191,383,563,1531}=true := by decide +kernel

theorem hc313 : searchClosed 22 11 {47,127,191,383,563,1151,1531}=true := by decide +kernel

theorem hc314 : searchClosed 22 11 {47,127,191,383,563,1523,1531}=true := by decide +kernel

theorem hc315 : searchClosed 23 10 {47,127,191,383,563}=true := close_split (k:=22) (L:=10) (P:={47,127,191,383,563}) [{47,127,191,383,563},{47,127,191,383,563,1151},{47,127,191,383,563,1523},{47,127,191,383,563,1531},{47,127,191,383,563,1151,1531},{47,127,191,383,563,1523,1531}] (by decide +kernel) ⟨hc309,hc310,hc311,hc312,hc313,hc314,True.intro⟩

theorem hc316 : searchClosed 22 11 {47,127,191,383,751,1151}=true := by decide +kernel

theorem hc317 : searchClosed 22 11 {47,127,191,383,751,1523}=true := by decide +kernel

theorem hc318 : searchClosed 22 11 {47,127,191,383,751,1531}=true := by decide +kernel

theorem hc319 : searchClosed 22 11 {47,127,191,383,751,1151,1523}=true := by decide +kernel

theorem hc320 : searchClosed 22 11 {47,127,191,383,751,1151,1531}=true := by decide +kernel

theorem hc321 : searchClosed 22 11 {47,127,191,383,751,1523,1531}=true := by decide +kernel

theorem hc322 : searchClosed 22 11 {47,127,191,383,751,1151,1523,1531}=true := by decide +kernel

theorem hc323 : searchClosed 23 10 {47,127,191,383,751}=true := close_split (k:=22) (L:=10) (P:={47,127,191,383,751}) [{47,127,191,383,751,1151},{47,127,191,383,751,1523},{47,127,191,383,751,1531},{47,127,191,383,751,1151,1523},{47,127,191,383,751,1151,1531},{47,127,191,383,751,1523,1531},{47,127,191,383,751,1151,1523,1531}] (by decide +kernel) ⟨hc316,hc317,hc318,hc319,hc320,hc321,hc322,True.intro⟩

theorem hc324 : searchClosed 23 10 {47,127,191,383,761}=true := by decide +kernel

theorem hc325 : searchClosed 23 10 {47,127,191,383,863}=true := by decide +kernel

theorem hc326 : searchClosed 23 10 {47,127,191,383,563,761}=true := by decide +kernel

theorem hc327 : searchClosed 23 10 {47,127,191,383,751,761}=true := by decide +kernel

theorem hc328 : searchClosed 23 10 {47,127,191,383,751,863}=true := by decide +kernel

theorem hc329 : searchClosed 24 9 {47,127,191,383}=true := close_split (k:=23) (L:=9) (P:={47,127,191,383}) [{47,127,191,383},{47,127,191,383,563},{47,127,191,383,751},{47,127,191,383,761},{47,127,191,383,863},{47,127,191,383,563,761},{47,127,191,383,751,761},{47,127,191,383,751,863}] (by decide +kernel) ⟨hc308,hc315,hc323,hc324,hc325,hc326,hc327,hc328,True.intro⟩

theorem hc330 : searchClosed 23 10 {47,127,191,431}=true := by decide +kernel

theorem hc331 : searchClosed 23 10 {47,127,191,431,563}=true := by decide +kernel

theorem hc332 : searchClosed 23 10 {47,127,191,431,751}=true := by decide +kernel

theorem hc333 : searchClosed 23 10 {47,127,191,431,761}=true := by decide +kernel

theorem hc334 : searchClosed 23 10 {47,127,191,431,751,761}=true := by decide +kernel

theorem hc335 : searchClosed 24 9 {47,127,191,431}=true := close_split (k:=23) (L:=9) (P:={47,127,191,431}) [{47,127,191,431},{47,127,191,431,563},{47,127,191,431,751},{47,127,191,431,761},{47,127,191,431,751,761}] (by decide +kernel) ⟨hc330,hc331,hc332,hc333,hc334,True.intro⟩

end HalfForest
end Erdos1052SeedBudget
