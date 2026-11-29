import SeedBudget.SevenTableParts.Part0043

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc900 : searchClosed 50 11 {47,71,127,281,283,383,761,1123,1697}=true := by decide +kernel

theorem hc901 : searchClosed 50 11 {47,71,127,281,283,383,761,1531,1697}=true := by decide +kernel

theorem hc902 : searchClosed 50 11 {47,71,127,281,283,383,761,1123,1531,1697}=true := by decide +kernel

theorem hc903 : searchClosed 51 10 {47,71,127,281,283,383,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281,283,383,761}) [{47,71,127,281,283,383,761},{47,71,127,281,283,383,761,1123},{47,71,127,281,283,383,761,1531},{47,71,127,281,283,383,761,1697},{47,71,127,281,283,383,761,1123,1531},{47,71,127,281,283,383,761,1123,1697},{47,71,127,281,283,383,761,1531,1697},{47,71,127,281,283,383,761,1123,1531,1697}] (by decide +kernel) ⟨hc895,hc896,hc897,hc898,hc899,hc900,hc901,hc902,True.intro⟩

theorem hc904 : searchClosed 52 9 {47,71,127,281,283,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,281,283,383}) [{47,71,127,281,283,383},{47,71,127,281,283,383,761}] (by decide +kernel) ⟨hc894,hc903,True.intro⟩

theorem hc905 : searchClosed 50 11 {47,71,127,281,283,431}=true := by decide +kernel

theorem hc906 : searchClosed 50 11 {47,71,127,281,283,431,1123}=true := by decide +kernel

theorem hc907 : searchClosed 50 11 {47,71,127,281,283,431,1723}=true := by decide +kernel

theorem hc908 : searchClosed 50 11 {47,71,127,281,283,431,1123,1723}=true := by decide +kernel

theorem hc909 : searchClosed 51 10 {47,71,127,281,283,431}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281,283,431}) [{47,71,127,281,283,431},{47,71,127,281,283,431,1123},{47,71,127,281,283,431,1723},{47,71,127,281,283,431,1123,1723}] (by decide +kernel) ⟨hc905,hc906,hc907,hc908,True.intro⟩

theorem hc910 : searchClosed 52 9 {47,71,127,281,283,431}=true := close_split (k:=51) (L:=9) (P:={47,71,127,281,283,431}) [{47,71,127,281,283,431}] (by decide +kernel) ⟨hc909,True.intro⟩

theorem hc911 : searchClosed 50 11 {47,71,127,283,383,431}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
