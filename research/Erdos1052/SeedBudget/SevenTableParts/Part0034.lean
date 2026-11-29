import SeedBudget.SevenTableParts.Part0033

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc744 : searchClosed 51 10 {47,71,127,383,563,761}=true := by decide +kernel

theorem hc745 : searchClosed 51 10 {47,71,127,383,751,761}=true := by decide +kernel

theorem hc746 : searchClosed 51 10 {47,71,127,383,751,863}=true := by decide +kernel

theorem hc747 : searchClosed 52 9 {47,71,127,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,383}) [{47,71,127,383},{47,71,127,383,563},{47,71,127,383,751},{47,71,127,383,761},{47,71,127,383,863},{47,71,127,383,563,761},{47,71,127,383,751,761},{47,71,127,383,751,863}] (by decide +kernel) ⟨hc719,hc728,hc741,hc742,hc743,hc744,hc745,hc746,True.intro⟩

theorem hc748 : searchClosed 51 10 {47,71,127,431}=true := by decide +kernel

theorem hc749 : searchClosed 51 10 {47,71,127,431,563}=true := by decide +kernel

theorem hc750 : searchClosed 51 10 {47,71,127,431,751}=true := by decide +kernel

theorem hc751 : searchClosed 51 10 {47,71,127,431,761}=true := by decide +kernel

theorem hc752 : searchClosed 51 10 {47,71,127,431,751,761}=true := by decide +kernel

theorem hc753 : searchClosed 52 9 {47,71,127,431}=true := close_split (k:=51) (L:=9) (P:={47,71,127,431}) [{47,71,127,431},{47,71,127,431,563},{47,71,127,431,751},{47,71,127,431,761},{47,71,127,431,751,761}] (by decide +kernel) ⟨hc748,hc749,hc750,hc751,hc752,True.intro⟩

theorem hc754 : searchClosed 50 11 {47,71,127,281,283}=true := by decide +kernel

theorem hc755 : searchClosed 50 11 {47,71,127,281,283,1123}=true := by decide +kernel

theorem hc756 : searchClosed 50 11 {47,71,127,281,283,1151}=true := by decide +kernel

theorem hc757 : searchClosed 50 11 {47,71,127,281,283,1523}=true := by decide +kernel

theorem hc758 : searchClosed 50 11 {47,71,127,281,283,1697}=true := by decide +kernel

theorem hc759 : searchClosed 50 11 {47,71,127,281,283,1123,1151}=true := by decide +kernel

theorem hc760 : searchClosed 50 11 {47,71,127,281,283,1123,1523}=true := by decide +kernel

theorem hc761 : searchClosed 50 11 {47,71,127,281,283,1123,1697}=true := by decide +kernel

theorem hc762 : searchClosed 50 11 {47,71,127,281,283,1151,1523}=true := by decide +kernel

theorem hc763 : searchClosed 50 11 {47,71,127,281,283,1151,1697}=true := by decide +kernel

theorem hc764 : searchClosed 50 11 {47,71,127,281,283,1523,1697}=true := by decide +kernel

theorem hc765 : searchClosed 50 11 {47,71,127,281,283,1123,1151,1523}=true := by decide +kernel

theorem hc766 : searchClosed 50 11 {47,71,127,281,283,1123,1151,1697}=true := by decide +kernel

theorem hc767 : searchClosed 50 11 {47,71,127,281,283,1123,1523,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
