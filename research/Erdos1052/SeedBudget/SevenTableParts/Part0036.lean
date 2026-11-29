import SeedBudget.SevenTableParts.Part0035

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc792 : searchClosed 50 11 {47,71,127,281,383,1123,1277,1531}=true := by decide +kernel

theorem hc793 : searchClosed 50 11 {47,71,127,281,383,1123,1523,1531}=true := by decide +kernel

theorem hc794 : searchClosed 51 10 {47,71,127,281,383}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281,383}) [{47,71,127,281,383},{47,71,127,281,383,1123},{47,71,127,281,383,1151},{47,71,127,281,383,1277},{47,71,127,281,383,1523},{47,71,127,281,383,1531},{47,71,127,281,383,1123,1151},{47,71,127,281,383,1123,1277},{47,71,127,281,383,1123,1523},{47,71,127,281,383,1123,1531},{47,71,127,281,383,1151,1531},{47,71,127,281,383,1277,1531},{47,71,127,281,383,1523,1531},{47,71,127,281,383,1123,1151,1531},{47,71,127,281,383,1123,1277,1531},{47,71,127,281,383,1123,1523,1531}] (by decide +kernel) ⟨hc778,hc779,hc780,hc781,hc782,hc783,hc784,hc785,hc786,hc787,hc788,hc789,hc790,hc791,hc792,hc793,True.intro⟩

theorem hc795 : searchClosed 50 11 {47,71,127,281,383,761}=true := by decide +kernel

theorem hc796 : searchClosed 50 11 {47,71,127,281,383,761,1123}=true := by decide +kernel

theorem hc797 : searchClosed 50 11 {47,71,127,281,383,761,1531}=true := by decide +kernel

theorem hc798 : searchClosed 50 11 {47,71,127,281,383,761,1123,1531}=true := by decide +kernel

theorem hc799 : searchClosed 51 10 {47,71,127,281,383,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,281,383,761}) [{47,71,127,281,383,761},{47,71,127,281,383,761,1123},{47,71,127,281,383,761,1531},{47,71,127,281,383,761,1123,1531}] (by decide +kernel) ⟨hc795,hc796,hc797,hc798,True.intro⟩

theorem hc800 : searchClosed 52 9 {47,71,127,281,383}=true := close_split (k:=51) (L:=9) (P:={47,71,127,281,383}) [{47,71,127,281,383},{47,71,127,281,383,761}] (by decide +kernel) ⟨hc794,hc799,True.intro⟩

theorem hc801 : searchClosed 52 9 {47,71,127,281,431}=true := by decide +kernel

theorem hc802 : searchClosed 50 11 {47,71,127,283,383}=true := by decide +kernel

theorem hc803 : searchClosed 50 11 {47,71,127,283,383,1151}=true := by decide +kernel

theorem hc804 : searchClosed 50 11 {47,71,127,283,383,1523}=true := by decide +kernel

theorem hc805 : searchClosed 50 11 {47,71,127,283,383,1531}=true := by decide +kernel

theorem hc806 : searchClosed 50 11 {47,71,127,283,383,1697}=true := by decide +kernel

theorem hc807 : searchClosed 50 11 {47,71,127,283,383,1151,1523}=true := by decide +kernel

theorem hc808 : searchClosed 50 11 {47,71,127,283,383,1151,1531}=true := by decide +kernel

theorem hc809 : searchClosed 50 11 {47,71,127,283,383,1151,1697}=true := by decide +kernel

theorem hc810 : searchClosed 50 11 {47,71,127,283,383,1523,1531}=true := by decide +kernel

theorem hc811 : searchClosed 50 11 {47,71,127,283,383,1523,1697}=true := by decide +kernel

theorem hc812 : searchClosed 50 11 {47,71,127,283,383,1531,1697}=true := by decide +kernel

theorem hc813 : searchClosed 50 11 {47,71,127,283,383,1151,1523,1531}=true := by decide +kernel

theorem hc814 : searchClosed 50 11 {47,71,127,283,383,1151,1531,1697}=true := by decide +kernel

theorem hc815 : searchClosed 50 11 {47,71,127,283,383,1523,1531,1697}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
