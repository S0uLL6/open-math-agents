import SeedBudget.HalfTableParts.Part043

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc888 : searchClosed 23 10 {47,53,191,211,751}=true := by decide +kernel

theorem hc889 : searchClosed 24 9 {47,53,191,211}=true := close_split (k:=23) (L:=9) (P:={47,53,191,211}) [{47,53,191,211},{47,53,191,211,563},{47,53,191,211,751}] (by decide +kernel) ⟨hc886,hc887,hc888,True.intro⟩

theorem hc890 : searchClosed 24 9 {47,53,191,211,281}=true := by decide +kernel

theorem hc891 : searchClosed 23 10 {47,53,191,211,383}=true := by decide +kernel

theorem hc892 : searchClosed 23 10 {47,53,191,211,383,751}=true := by decide +kernel

theorem hc893 : searchClosed 24 9 {47,53,191,211,383}=true := close_split (k:=23) (L:=9) (P:={47,53,191,211,383}) [{47,53,191,211,383},{47,53,191,211,383,751}] (by decide +kernel) ⟨hc891,hc892,True.intro⟩

theorem hc894 : searchClosed 23 10 {47,53,191,211,421}=true := by decide +kernel

theorem hc895 : searchClosed 23 10 {47,53,191,211,421,563}=true := by decide +kernel

theorem hc896 : searchClosed 23 10 {47,53,191,211,421,751}=true := by decide +kernel

theorem hc897 : searchClosed 24 9 {47,53,191,211,421}=true := close_split (k:=23) (L:=9) (P:={47,53,191,211,421}) [{47,53,191,211,421},{47,53,191,211,421,563},{47,53,191,211,421,751}] (by decide +kernel) ⟨hc894,hc895,hc896,True.intro⟩

theorem hc898 : searchClosed 24 9 {47,53,191,211,281,421}=true := by decide +kernel

theorem hc899 : searchClosed 23 10 {47,53,191,211,383,421}=true := by decide +kernel

theorem hc900 : searchClosed 23 10 {47,53,191,211,383,421,751}=true := by decide +kernel

theorem hc901 : searchClosed 24 9 {47,53,191,211,383,421}=true := close_split (k:=23) (L:=9) (P:={47,53,191,211,383,421}) [{47,53,191,211,383,421},{47,53,191,211,383,421,751}] (by decide +kernel) ⟨hc899,hc900,True.intro⟩

theorem hc902 : searchClosed 25 8 {47,53,191,211}=true := close_split (k:=24) (L:=8) (P:={47,53,191,211}) [{47,53,191,211},{47,53,191,211,281},{47,53,191,211,383},{47,53,191,211,421},{47,53,191,211,281,421},{47,53,191,211,383,421}] (by decide +kernel) ⟨hc889,hc890,hc893,hc897,hc898,hc901,True.intro⟩

theorem hc903 : searchClosed 26 7 {47,53}=true := close_split (k:=25) (L:=7) (P:={47,53}) [{47,53},{47,53,191},{47,53,211},{47,53,191,211}] (by decide +kernel) ⟨hc842,hc852,hc885,hc902,True.intro⟩

theorem hc904 : searchClosed 23 10 {47,53,71}=true := by decide +kernel

theorem hc905 : searchClosed 23 10 {47,53,71,751}=true := by decide +kernel

theorem hc906 : searchClosed 24 9 {47,53,71}=true := close_split (k:=23) (L:=9) (P:={47,53,71}) [{47,53,71},{47,53,71,751}] (by decide +kernel) ⟨hc904,hc905,True.intro⟩

theorem hc907 : searchClosed 23 10 {47,53,71,283}=true := by decide +kernel

theorem hc908 : searchClosed 21 12 {47,53,71,283,751}=true := by decide +kernel

theorem hc909 : searchClosed 20 13 {47,53,71,283,751,3391}=true := by decide +kernel

theorem hc910 : searchClosed 20 13 {47,53,71,283,751,3391,6007}=true := by decide +kernel

theorem hc911 : searchClosed 20 13 {47,53,71,283,751,3391,6781}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
