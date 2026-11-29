import SeedBudget.HalfTableParts.Part003

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc96 : searchClosed 23 10 {47,383}=true := by decide +kernel

theorem hc97 : searchClosed 23 10 {47,383,563}=true := by decide +kernel

theorem hc98 : searchClosed 23 10 {47,383,647}=true := by decide +kernel

theorem hc99 : searchClosed 23 10 {47,383,751}=true := by decide +kernel

theorem hc100 : searchClosed 23 10 {47,383,863}=true := by decide +kernel

theorem hc101 : searchClosed 23 10 {47,383,563,863}=true := by decide +kernel

theorem hc102 : searchClosed 23 10 {47,383,647,751}=true := by decide +kernel

theorem hc103 : searchClosed 23 10 {47,383,751,863}=true := by decide +kernel

theorem hc104 : searchClosed 24 9 {47,383}=true := close_split (k:=23) (L:=9) (P:={47,383}) [{47,383},{47,383,563},{47,383,647},{47,383,751},{47,383,863},{47,383,563,863},{47,383,647,751},{47,383,751,863}] (by decide +kernel) ⟨hc96,hc97,hc98,hc99,hc100,hc101,hc102,hc103,True.intro⟩

theorem hc105 : searchClosed 24 9 {47,431}=true := by decide +kernel

theorem hc106 : searchClosed 24 9 {47,281,383}=true := by decide +kernel

theorem hc107 : searchClosed 24 9 {47,281,431}=true := by decide +kernel

theorem hc108 : searchClosed 24 9 {47,383,431}=true := by decide +kernel

theorem hc109 : searchClosed 24 9 {47,281,383,431}=true := by decide +kernel

theorem hc110 : searchClosed 25 8 {47}=true := close_split (k:=24) (L:=8) (P:={47}) [{47},{47,281},{47,383},{47,431},{47,281,383},{47,281,431},{47,383,431},{47,281,383,431}] (by decide +kernel) ⟨hc94,hc95,hc104,hc105,hc106,hc107,hc108,hc109,True.intro⟩

theorem hc111 : searchClosed 23 10 {47,191}=true := by decide +kernel

theorem hc112 : searchClosed 23 10 {47,191,563}=true := by decide +kernel

theorem hc113 : searchClosed 23 10 {47,191,647}=true := by decide +kernel

theorem hc114 : searchClosed 23 10 {47,191,751}=true := by decide +kernel

theorem hc115 : searchClosed 23 10 {47,191,863}=true := by decide +kernel

theorem hc116 : searchClosed 23 10 {47,191,563,863}=true := by decide +kernel

theorem hc117 : searchClosed 23 10 {47,191,647,751}=true := by decide +kernel

theorem hc118 : searchClosed 23 10 {47,191,751,863}=true := by decide +kernel

theorem hc119 : searchClosed 24 9 {47,191}=true := close_split (k:=23) (L:=9) (P:={47,191}) [{47,191},{47,191,563},{47,191,647},{47,191,751},{47,191,863},{47,191,563,863},{47,191,647,751},{47,191,751,863}] (by decide +kernel) ⟨hc111,hc112,hc113,hc114,hc115,hc116,hc117,hc118,True.intro⟩

end HalfForest
end Erdos1052SeedBudget
