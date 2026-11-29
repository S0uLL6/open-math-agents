import SeedBudget.SevenTableParts.Part0366

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3984 : searchClosed 49 12 {47,53,127,211,421,751,761,1151}=true := by decide +kernel

theorem hc3985 : searchClosed 50 11 {47,53,127,211,421,751,761,1151}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,421,751,761,1151}) [{47,53,127,211,421,751,761,1151}] (by decide +kernel) ⟨hc3984,True.intro⟩

theorem hc3986 : searchClosed 51 10 {47,53,127,211,421,751,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,421,751,761}) [{47,53,127,211,421,751,761},{47,53,127,211,421,751,761,1151}] (by decide +kernel) ⟨hc3983,hc3985,True.intro⟩

theorem hc3987 : searchClosed 51 10 {47,53,127,211,421,751,863}=true := by decide +kernel

theorem hc3988 : searchClosed 52 9 {47,53,127,211,421}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,421}) [{47,53,127,211,421},{47,53,127,211,421,563},{47,53,127,211,421,751},{47,53,127,211,421,761},{47,53,127,211,421,863},{47,53,127,211,421,563,761},{47,53,127,211,421,751,761},{47,53,127,211,421,751,863}] (by decide +kernel) ⟨hc3969,hc3973,hc3978,hc3979,hc3980,hc3982,hc3986,hc3987,True.intro⟩

theorem hc3989 : searchClosed 51 10 {47,53,127,211,431}=true := by decide +kernel

theorem hc3990 : searchClosed 51 10 {47,53,127,211,431,751}=true := by decide +kernel

theorem hc3991 : searchClosed 52 9 {47,53,127,211,431}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,431}) [{47,53,127,211,431},{47,53,127,211,431,751}] (by decide +kernel) ⟨hc3989,hc3990,True.intro⟩

theorem hc3992 : searchClosed 49 12 {47,53,127,211,281,383}=true := by decide +kernel

theorem hc3993 : searchClosed 49 12 {47,53,127,211,281,383,2297}=true := by decide +kernel

theorem hc3994 : searchClosed 49 12 {47,53,127,211,281,383,2531}=true := by decide +kernel

theorem hc3995 : searchClosed 49 12 {47,53,127,211,281,383,3371}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
