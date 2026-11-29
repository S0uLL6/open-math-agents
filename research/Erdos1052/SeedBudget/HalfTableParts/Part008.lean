import SeedBudget.HalfTableParts.Part007

namespace Erdos1052SeedBudget
namespace HalfForest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc192 : searchClosed 25 8 {47,71}=true := close_split (k:=24) (L:=8) (P:={47,71}) [{47,71},{47,71,281},{47,71,283},{47,71,383},{47,71,431},{47,71,281,283},{47,71,281,383},{47,71,283,383},{47,71,283,431},{47,71,281,283,383}] (by decide +kernel) ⟨hc128,hc136,hc142,hc152,hc153,hc161,hc162,hc178,hc181,hc191,True.intro⟩

theorem hc193 : searchClosed 23 10 {47,71,191}=true := by decide +kernel

theorem hc194 : searchClosed 23 10 {47,71,191,563}=true := by decide +kernel

theorem hc195 : searchClosed 23 10 {47,71,191,751}=true := by decide +kernel

theorem hc196 : searchClosed 24 9 {47,71,191}=true := close_split (k:=23) (L:=9) (P:={47,71,191}) [{47,71,191},{47,71,191,563},{47,71,191,751}] (by decide +kernel) ⟨hc193,hc194,hc195,True.intro⟩

theorem hc197 : searchClosed 24 9 {47,71,191,281}=true := by decide +kernel

theorem hc198 : searchClosed 23 10 {47,71,191,283}=true := by decide +kernel

theorem hc199 : searchClosed 23 10 {47,71,191,283,563}=true := by decide +kernel

theorem hc200 : searchClosed 23 10 {47,71,191,283,751}=true := by decide +kernel

theorem hc201 : searchClosed 24 9 {47,71,191,283}=true := close_split (k:=23) (L:=9) (P:={47,71,191,283}) [{47,71,191,283},{47,71,191,283,563},{47,71,191,283,751}] (by decide +kernel) ⟨hc198,hc199,hc200,True.intro⟩

theorem hc202 : searchClosed 23 10 {47,71,191,383}=true := by decide +kernel

theorem hc203 : searchClosed 23 10 {47,71,191,383,563}=true := by decide +kernel

theorem hc204 : searchClosed 23 10 {47,71,191,383,751}=true := by decide +kernel

theorem hc205 : searchClosed 24 9 {47,71,191,383}=true := close_split (k:=23) (L:=9) (P:={47,71,191,383}) [{47,71,191,383},{47,71,191,383,563},{47,71,191,383,751}] (by decide +kernel) ⟨hc202,hc203,hc204,True.intro⟩

theorem hc206 : searchClosed 24 9 {47,71,191,281,283}=true := by decide +kernel

theorem hc207 : searchClosed 24 9 {47,71,191,281,383}=true := by decide +kernel

theorem hc208 : searchClosed 23 10 {47,71,191,283,383}=true := by decide +kernel

theorem hc209 : searchClosed 23 10 {47,71,191,283,383,563}=true := by decide +kernel

theorem hc210 : searchClosed 23 10 {47,71,191,283,383,751}=true := by decide +kernel

theorem hc211 : searchClosed 24 9 {47,71,191,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,191,283,383}) [{47,71,191,283,383},{47,71,191,283,383,563},{47,71,191,283,383,751}] (by decide +kernel) ⟨hc208,hc209,hc210,True.intro⟩

theorem hc212 : searchClosed 23 10 {47,71,191,281,283,383}=true := by decide +kernel

theorem hc213 : searchClosed 24 9 {47,71,191,281,283,383}=true := close_split (k:=23) (L:=9) (P:={47,71,191,281,283,383}) [{47,71,191,281,283,383}] (by decide +kernel) ⟨hc212,True.intro⟩

theorem hc214 : searchClosed 25 8 {47,71,191}=true := close_split (k:=24) (L:=8) (P:={47,71,191}) [{47,71,191},{47,71,191,281},{47,71,191,283},{47,71,191,383},{47,71,191,281,283},{47,71,191,281,383},{47,71,191,283,383},{47,71,191,281,283,383}] (by decide +kernel) ⟨hc196,hc197,hc201,hc205,hc206,hc207,hc211,hc213,True.intro⟩

theorem hc215 : searchClosed 26 7 {47,71}=true := close_split (k:=25) (L:=7) (P:={47,71}) [{47,71},{47,71,191}] (by decide +kernel) ⟨hc192,hc214,True.intro⟩

end HalfForest
end Erdos1052SeedBudget
