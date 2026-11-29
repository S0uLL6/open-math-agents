import SeedBudget.HalfTableParts.Part006

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc168 : searchClosed 22 11 {47,71,283,383,1531,1697}=true := by decide +kernel

theorem hc169 : searchClosed 23 10 {47,71,283,383}=true := close_split (k:=22) (L:=10) (P:={47,71,283,383}) [{47,71,283,383},{47,71,283,383,1151},{47,71,283,383,1531},{47,71,283,383,1697},{47,71,283,383,1151,1531},{47,71,283,383,1531,1697}] (by decide +kernel) ⟨hc163,hc164,hc165,hc166,hc167,hc168,True.intro⟩

theorem hc170 : searchClosed 23 10 {47,71,283,383,563}=true := by decide +kernel

theorem hc171 : searchClosed 22 11 {47,71,283,383,751}=true := by decide +kernel

theorem hc172 : searchClosed 22 11 {47,71,283,383,751,1151}=true := by decide +kernel

theorem hc173 : searchClosed 22 11 {47,71,283,383,751,1531}=true := by decide +kernel

theorem hc174 : searchClosed 22 11 {47,71,283,383,751,1697}=true := by decide +kernel

theorem hc175 : searchClosed 22 11 {47,71,283,383,751,1151,1531}=true := by decide +kernel

theorem hc176 : searchClosed 22 11 {47,71,283,383,751,1531,1697}=true := by decide +kernel

theorem hc177 : searchClosed 23 10 {47,71,283,383,751}=true := close_split (k:=22) (L:=10) (P:={47,71,283,383,751}) [{47,71,283,383,751},{47,71,283,383,751,1151},{47,71,283,383,751,1531},{47,71,283,383,751,1697},{47,71,283,383,751,1151,1531},{47,71,283,383,751,1531,1697}] (by decide +kernel) ⟨hc171,hc172,hc173,hc174,hc175,hc176,True.intro⟩

theorem hc178 : searchClosed 24 9 {47,71,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,283,383}) [{47,71,283,383},{47,71,283,383,563},{47,71,283,383,751}] (by decide +kernel) ⟨hc169,hc170,hc177,True.intro⟩

theorem hc179 : searchClosed 23 10 {47,71,283,431}=true := by decide +kernel

theorem hc180 : searchClosed 23 10 {47,71,283,431,751}=true := by decide +kernel

theorem hc181 : searchClosed 24 9 {47,71,283,431}=true := close_split (k:=23) (L:=9) (P:={47,71,283,431}) [{47,71,283,431},{47,71,283,431,751}] (by decide +kernel) ⟨hc179,hc180,True.intro⟩

theorem hc182 : searchClosed 22 11 {47,71,281,283,383}=true := by decide +kernel

theorem hc183 : searchClosed 22 11 {47,71,281,283,383,1123}=true := by decide +kernel

theorem hc184 : searchClosed 22 11 {47,71,281,283,383,1531}=true := by decide +kernel

theorem hc185 : searchClosed 22 11 {47,71,281,283,383,1697}=true := by decide +kernel

theorem hc186 : searchClosed 22 11 {47,71,281,283,383,1123,1531}=true := by decide +kernel

theorem hc187 : searchClosed 22 11 {47,71,281,283,383,1123,1697}=true := by decide +kernel

theorem hc188 : searchClosed 22 11 {47,71,281,283,383,1531,1697}=true := by decide +kernel

theorem hc189 : searchClosed 22 11 {47,71,281,283,383,1123,1531,1697}=true := by decide +kernel

theorem hc190 : searchClosed 23 10 {47,71,281,283,383}=true := close_split (k:=22) (L:=10) (P:={47,71,281,283,383}) [{47,71,281,283,383},{47,71,281,283,383,1123},{47,71,281,283,383,1531},{47,71,281,283,383,1697},{47,71,281,283,383,1123,1531},{47,71,281,283,383,1123,1697},{47,71,281,283,383,1531,1697},{47,71,281,283,383,1123,1531,1697}] (by decide +kernel) ⟨hc182,hc183,hc184,hc185,hc186,hc187,hc188,hc189,True.intro⟩

theorem hc191 : searchClosed 24 9 {47,71,281,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,281,283,383}) [{47,71,281,283,383}] (by decide +kernel) ⟨hc190,True.intro⟩

end HalfForest
end Erdos1052SeedBudget
