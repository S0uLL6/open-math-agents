import SeedBudget.HalfTableParts.Part005

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc144 : searchClosed 23 10 {47,71,383,563}=true := by decide +kernel

theorem hc145 : searchClosed 22 11 {47,71,383,751}=true := by decide +kernel

theorem hc146 : searchClosed 22 11 {47,71,383,751,1151}=true := by decide +kernel

theorem hc147 : searchClosed 22 11 {47,71,383,751,1277}=true := by decide +kernel

theorem hc148 : searchClosed 22 11 {47,71,383,751,1531}=true := by decide +kernel

theorem hc149 : searchClosed 22 11 {47,71,383,751,1151,1531}=true := by decide +kernel

theorem hc150 : searchClosed 22 11 {47,71,383,751,1277,1531}=true := by decide +kernel

theorem hc151 : searchClosed 23 10 {47,71,383,751}=true := close_split (k:=22) (L:=10) (P:={47,71,383,751}) [{47,71,383,751},{47,71,383,751,1151},{47,71,383,751,1277},{47,71,383,751,1531},{47,71,383,751,1151,1531},{47,71,383,751,1277,1531}] (by decide +kernel) ⟨hc145,hc146,hc147,hc148,hc149,hc150,True.intro⟩

theorem hc152 : searchClosed 24 9 {47,71,383}=true := close_split (k:=23) (L:=9) (P:={47,71,383}) [{47,71,383},{47,71,383,563},{47,71,383,751}] (by decide +kernel) ⟨hc143,hc144,hc151,True.intro⟩

theorem hc153 : searchClosed 24 9 {47,71,431}=true := by decide +kernel

theorem hc154 : searchClosed 22 11 {47,71,281,283}=true := by decide +kernel

theorem hc155 : searchClosed 22 11 {47,71,281,283,1123}=true := by decide +kernel

theorem hc156 : searchClosed 22 11 {47,71,281,283,1151}=true := by decide +kernel

theorem hc157 : searchClosed 22 11 {47,71,281,283,1697}=true := by decide +kernel

theorem hc158 : searchClosed 22 11 {47,71,281,283,1123,1151}=true := by decide +kernel

theorem hc159 : searchClosed 22 11 {47,71,281,283,1123,1697}=true := by decide +kernel

theorem hc160 : searchClosed 23 10 {47,71,281,283}=true := close_split (k:=22) (L:=10) (P:={47,71,281,283}) [{47,71,281,283},{47,71,281,283,1123},{47,71,281,283,1151},{47,71,281,283,1697},{47,71,281,283,1123,1151},{47,71,281,283,1123,1697}] (by decide +kernel) ⟨hc154,hc155,hc156,hc157,hc158,hc159,True.intro⟩

theorem hc161 : searchClosed 24 9 {47,71,281,283}=true := close_split (k:=23) (L:=9) (P:={47,71,281,283}) [{47,71,281,283}] (by decide +kernel) ⟨hc160,True.intro⟩

theorem hc162 : searchClosed 24 9 {47,71,281,383}=true := by decide +kernel

theorem hc163 : searchClosed 22 11 {47,71,283,383}=true := by decide +kernel

theorem hc164 : searchClosed 22 11 {47,71,283,383,1151}=true := by decide +kernel

theorem hc165 : searchClosed 22 11 {47,71,283,383,1531}=true := by decide +kernel

theorem hc166 : searchClosed 22 11 {47,71,283,383,1697}=true := by decide +kernel

theorem hc167 : searchClosed 22 11 {47,71,283,383,1151,1531}=true := by decide +kernel

end HalfForest
end Erdos1052SeedBudget
