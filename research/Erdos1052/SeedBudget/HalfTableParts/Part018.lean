import SeedBudget.HalfTableParts.Part017

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc432 : searchClosed 22 11 {47,71,127,383,751,1277,1531}=true := by decide +kernel

theorem hc433 : searchClosed 22 11 {47,71,127,383,751,1523,1531}=true := by decide +kernel

theorem hc434 : searchClosed 23 10 {47,71,127,383,751}=true := close_split (k:=22) (L:=10) (P:={47,71,127,383,751}) [{47,71,127,383,751},{47,71,127,383,751,1151},{47,71,127,383,751,1277},{47,71,127,383,751,1523},{47,71,127,383,751,1531},{47,71,127,383,751,1151,1531},{47,71,127,383,751,1277,1531},{47,71,127,383,751,1523,1531}] (by decide +kernel) ⟨hc426,hc427,hc428,hc429,hc430,hc431,hc432,hc433,True.intro⟩

theorem hc435 : searchClosed 23 10 {47,71,127,383,761}=true := by decide +kernel

theorem hc436 : searchClosed 23 10 {47,71,127,383,563,761}=true := by decide +kernel

theorem hc437 : searchClosed 23 10 {47,71,127,383,751,761}=true := by decide +kernel

theorem hc438 : searchClosed 24 9 {47,71,127,383}=true := close_split (k:=23) (L:=9) (P:={47,71,127,383}) [{47,71,127,383},{47,71,127,383,563},{47,71,127,383,751},{47,71,127,383,761},{47,71,127,383,563,761},{47,71,127,383,751,761}] (by decide +kernel) ⟨hc424,hc425,hc434,hc435,hc436,hc437,True.intro⟩

theorem hc439 : searchClosed 23 10 {47,71,127,431}=true := by decide +kernel

theorem hc440 : searchClosed 23 10 {47,71,127,431,751}=true := by decide +kernel

theorem hc441 : searchClosed 24 9 {47,71,127,431}=true := close_split (k:=23) (L:=9) (P:={47,71,127,431}) [{47,71,127,431},{47,71,127,431,751}] (by decide +kernel) ⟨hc439,hc440,True.intro⟩

theorem hc442 : searchClosed 22 11 {47,71,127,281,283}=true := by decide +kernel

theorem hc443 : searchClosed 22 11 {47,71,127,281,283,1123}=true := by decide +kernel

theorem hc444 : searchClosed 22 11 {47,71,127,281,283,1151}=true := by decide +kernel

theorem hc445 : searchClosed 22 11 {47,71,127,281,283,1523}=true := by decide +kernel

theorem hc446 : searchClosed 22 11 {47,71,127,281,283,1697}=true := by decide +kernel

theorem hc447 : searchClosed 22 11 {47,71,127,281,283,1123,1151}=true := by decide +kernel

theorem hc448 : searchClosed 22 11 {47,71,127,281,283,1123,1523}=true := by decide +kernel

theorem hc449 : searchClosed 22 11 {47,71,127,281,283,1123,1697}=true := by decide +kernel

theorem hc450 : searchClosed 22 11 {47,71,127,281,283,1523,1697}=true := by decide +kernel

theorem hc451 : searchClosed 22 11 {47,71,127,281,283,1123,1523,1697}=true := by decide +kernel

theorem hc452 : searchClosed 23 10 {47,71,127,281,283}=true := close_split (k:=22) (L:=10) (P:={47,71,127,281,283}) [{47,71,127,281,283},{47,71,127,281,283,1123},{47,71,127,281,283,1151},{47,71,127,281,283,1523},{47,71,127,281,283,1697},{47,71,127,281,283,1123,1151},{47,71,127,281,283,1123,1523},{47,71,127,281,283,1123,1697},{47,71,127,281,283,1523,1697},{47,71,127,281,283,1123,1523,1697}] (by decide +kernel) ⟨hc442,hc443,hc444,hc445,hc446,hc447,hc448,hc449,hc450,hc451,True.intro⟩

theorem hc453 : searchClosed 22 11 {47,71,127,281,283,761}=true := by decide +kernel

theorem hc454 : searchClosed 22 11 {47,71,127,281,283,761,1123}=true := by decide +kernel

theorem hc455 : searchClosed 22 11 {47,71,127,281,283,761,1697}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
