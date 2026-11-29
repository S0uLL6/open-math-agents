import SeedBudget.SevenTableParts.Part0407

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4620 : searchClosed 51 10 {47,53,127,211,383,421,751,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383,421,751,761}) [{47,53,127,211,383,421,751,761},{47,53,127,211,383,421,751,761,1531}] (by decide +kernel) ⟨hc4580,hc4619,True.intro⟩

theorem hc4621 : searchClosed 52 9 {47,53,127,211,383,421}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,383,421}) [{47,53,127,211,383,421},{47,53,127,211,383,421,563},{47,53,127,211,383,421,751},{47,53,127,211,383,421,761},{47,53,127,211,383,421,563,761},{47,53,127,211,383,421,751,761}] (by decide +kernel) ⟨hc4230,hc4289,hc4535,hc4554,hc4565,hc4620,True.intro⟩

theorem hc4622 : searchClosed 51 10 {47,53,127,211,421,431}=true := by decide +kernel

theorem hc4623 : searchClosed 50 11 {47,53,127,211,421,431,751}=true := by decide +kernel

theorem hc4624 : searchClosed 50 11 {47,53,127,211,421,431,751,1723}=true := by decide +kernel

theorem hc4625 : searchClosed 51 10 {47,53,127,211,421,431,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,421,431,751}) [{47,53,127,211,421,431,751},{47,53,127,211,421,431,751,1723}] (by decide +kernel) ⟨hc4623,hc4624,True.intro⟩

theorem hc4626 : searchClosed 52 9 {47,53,127,211,421,431}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,421,431}) [{47,53,127,211,421,431},{47,53,127,211,421,431,751}] (by decide +kernel) ⟨hc4622,hc4625,True.intro⟩

theorem hc4627 : searchClosed 49 12 {47,53,127,211,281,383,421}=true := by decide +kernel

theorem hc4628 : searchClosed 49 12 {47,53,127,211,281,383,421,2297}=true := by decide +kernel

theorem hc4629 : searchClosed 49 12 {47,53,127,211,281,383,421,3371}=true := by decide +kernel

theorem hc4630 : searchClosed 50 11 {47,53,127,211,281,383,421}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,421}) [{47,53,127,211,281,383,421},{47,53,127,211,281,383,421,2297},{47,53,127,211,281,383,421,3371}] (by decide +kernel) ⟨hc4627,hc4628,hc4629,True.intro⟩

theorem hc4631 : searchClosed 48 13 {47,53,127,211,281,383,421,1123}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
