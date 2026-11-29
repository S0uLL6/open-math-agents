import SeedBudget.SevenTableParts.Part0034

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc768 : searchClosed 51 10 {47,71,127,281,283}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281,283}) [{47,71,127,281,283},{47,71,127,281,283,1123},{47,71,127,281,283,1151},{47,71,127,281,283,1523},{47,71,127,281,283,1697},{47,71,127,281,283,1123,1151},{47,71,127,281,283,1123,1523},{47,71,127,281,283,1123,1697},{47,71,127,281,283,1151,1523},{47,71,127,281,283,1151,1697},{47,71,127,281,283,1523,1697},{47,71,127,281,283,1123,1151,1523},{47,71,127,281,283,1123,1151,1697},{47,71,127,281,283,1123,1523,1697}] (by decide +kernel) ⟨hc754,hc755,hc756,hc757,hc758,hc759,hc760,hc761,hc762,hc763,hc764,hc765,hc766,hc767,True.intro⟩

theorem hc769 : searchClosed 50 11 {47,71,127,281,283,761}=true := by decide +kernel

theorem hc770 : searchClosed 50 11 {47,71,127,281,283,761,1123}=true := by decide +kernel

theorem hc771 : searchClosed 50 11 {47,71,127,281,283,761,1151}=true := by decide +kernel

theorem hc772 : searchClosed 50 11 {47,71,127,281,283,761,1697}=true := by decide +kernel

theorem hc773 : searchClosed 50 11 {47,71,127,281,283,761,1123,1151}=true := by decide +kernel

theorem hc774 : searchClosed 50 11 {47,71,127,281,283,761,1123,1697}=true := by decide +kernel

theorem hc775 : searchClosed 51 10 {47,71,127,281,283,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281,283,761}) [{47,71,127,281,283,761},{47,71,127,281,283,761,1123},{47,71,127,281,283,761,1151},{47,71,127,281,283,761,1697},{47,71,127,281,283,761,1123,1151},{47,71,127,281,283,761,1123,1697}] (by decide +kernel) ⟨hc769,hc770,hc771,hc772,hc773,hc774,True.intro⟩

theorem hc776 : searchClosed 51 10 {47,71,127,281,283,863}=true := by decide +kernel

theorem hc777 : searchClosed 52 9 {47,71,127,281,283}=true := close_split (k:=51) (L:=9) (P:={47,71,127,281,283}) [{47,71,127,281,283},{47,71,127,281,283,761},{47,71,127,281,283,863}] (by decide +kernel) ⟨hc768,hc775,hc776,True.intro⟩

theorem hc778 : searchClosed 50 11 {47,71,127,281,383}=true := by decide +kernel

theorem hc779 : searchClosed 50 11 {47,71,127,281,383,1123}=true := by decide +kernel

theorem hc780 : searchClosed 50 11 {47,71,127,281,383,1151}=true := by decide +kernel

theorem hc781 : searchClosed 50 11 {47,71,127,281,383,1277}=true := by decide +kernel

theorem hc782 : searchClosed 50 11 {47,71,127,281,383,1523}=true := by decide +kernel

theorem hc783 : searchClosed 50 11 {47,71,127,281,383,1531}=true := by decide +kernel

theorem hc784 : searchClosed 50 11 {47,71,127,281,383,1123,1151}=true := by decide +kernel

theorem hc785 : searchClosed 50 11 {47,71,127,281,383,1123,1277}=true := by decide +kernel

theorem hc786 : searchClosed 50 11 {47,71,127,281,383,1123,1523}=true := by decide +kernel

theorem hc787 : searchClosed 50 11 {47,71,127,281,383,1123,1531}=true := by decide +kernel

theorem hc788 : searchClosed 50 11 {47,71,127,281,383,1151,1531}=true := by decide +kernel

theorem hc789 : searchClosed 50 11 {47,71,127,281,383,1277,1531}=true := by decide +kernel

theorem hc790 : searchClosed 50 11 {47,71,127,281,383,1523,1531}=true := by decide +kernel

theorem hc791 : searchClosed 50 11 {47,71,127,281,383,1123,1151,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
