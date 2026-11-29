import SeedBudget.HalfTableParts.Part016

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc408 : searchClosed 22 11 {47,71,127,283,751,1523,1697}=true := by decide +kernel

theorem hc409 : searchClosed 23 10 {47,71,127,283,751}=true := close_split (k:=22) (L:=10) (P:={47,71,127,283,751}) [{47,71,127,283,751},{47,71,127,283,751,1151},{47,71,127,283,751,1523},{47,71,127,283,751,1697},{47,71,127,283,751,1151,1523},{47,71,127,283,751,1151,1697},{47,71,127,283,751,1523,1697}] (by decide +kernel) ⟨hc402,hc403,hc404,hc405,hc406,hc407,hc408,True.intro⟩

theorem hc410 : searchClosed 23 10 {47,71,127,283,761}=true := by decide +kernel

theorem hc411 : searchClosed 23 10 {47,71,127,283,863}=true := by decide +kernel

theorem hc412 : searchClosed 23 10 {47,71,127,283,563,761}=true := by decide +kernel

theorem hc413 : searchClosed 23 10 {47,71,127,283,751,761}=true := by decide +kernel

theorem hc414 : searchClosed 23 10 {47,71,127,283,751,863}=true := by decide +kernel

theorem hc415 : searchClosed 24 9 {47,71,127,283}=true := close_split (k:=23) (L:=9) (P:={47,71,127,283}) [{47,71,127,283},{47,71,127,283,563},{47,71,127,283,751},{47,71,127,283,761},{47,71,127,283,863},{47,71,127,283,563,761},{47,71,127,283,751,761},{47,71,127,283,751,863}] (by decide +kernel) ⟨hc400,hc401,hc409,hc410,hc411,hc412,hc413,hc414,True.intro⟩

theorem hc416 : searchClosed 22 11 {47,71,127,383}=true := by decide +kernel

theorem hc417 : searchClosed 22 11 {47,71,127,383,1151}=true := by decide +kernel

theorem hc418 : searchClosed 22 11 {47,71,127,383,1277}=true := by decide +kernel

theorem hc419 : searchClosed 22 11 {47,71,127,383,1523}=true := by decide +kernel

theorem hc420 : searchClosed 22 11 {47,71,127,383,1531}=true := by decide +kernel

theorem hc421 : searchClosed 22 11 {47,71,127,383,1151,1531}=true := by decide +kernel

theorem hc422 : searchClosed 22 11 {47,71,127,383,1277,1531}=true := by decide +kernel

theorem hc423 : searchClosed 22 11 {47,71,127,383,1523,1531}=true := by decide +kernel

theorem hc424 : searchClosed 23 10 {47,71,127,383}=true := close_split (k:=22) (L:=10) (P:={47,71,127,383}) [{47,71,127,383},{47,71,127,383,1151},{47,71,127,383,1277},{47,71,127,383,1523},{47,71,127,383,1531},{47,71,127,383,1151,1531},{47,71,127,383,1277,1531},{47,71,127,383,1523,1531}] (by decide +kernel) ⟨hc416,hc417,hc418,hc419,hc420,hc421,hc422,hc423,True.intro⟩

theorem hc425 : searchClosed 23 10 {47,71,127,383,563}=true := by decide +kernel

theorem hc426 : searchClosed 22 11 {47,71,127,383,751}=true := by decide +kernel

theorem hc427 : searchClosed 22 11 {47,71,127,383,751,1151}=true := by decide +kernel

theorem hc428 : searchClosed 22 11 {47,71,127,383,751,1277}=true := by decide +kernel

theorem hc429 : searchClosed 22 11 {47,71,127,383,751,1523}=true := by decide +kernel

theorem hc430 : searchClosed 22 11 {47,71,127,383,751,1531}=true := by decide +kernel

theorem hc431 : searchClosed 22 11 {47,71,127,383,751,1151,1531}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
