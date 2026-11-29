import SeedBudget.HalfTableParts.Part048

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc1008 : searchClosed 22 11 {47,53,127,383,751,1523,1531}=true := by decide +kernel

theorem hc1009 : searchClosed 23 10 {47,53,127,383,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,383,751}) [{47,53,127,383,751},{47,53,127,383,751,1523},{47,53,127,383,751,1531},{47,53,127,383,751,1523,1531}] (by decide +kernel) ⟨hc999,hc1000,hc1007,hc1008,True.intro⟩

theorem hc1010 : searchClosed 22 11 {47,53,127,383,761}=true := by decide +kernel

theorem hc1011 : searchClosed 22 11 {47,53,127,383,761,1531}=true := by decide +kernel

theorem hc1012 : searchClosed 23 10 {47,53,127,383,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,383,761}) [{47,53,127,383,761},{47,53,127,383,761,1531}] (by decide +kernel) ⟨hc1010,hc1011,True.intro⟩

theorem hc1013 : searchClosed 22 11 {47,53,127,383,751,761}=true := by decide +kernel

theorem hc1014 : searchClosed 22 11 {47,53,127,383,751,761,1531}=true := by decide +kernel

theorem hc1015 : searchClosed 23 10 {47,53,127,383,751,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,383,751,761}) [{47,53,127,383,751,761},{47,53,127,383,751,761,1531}] (by decide +kernel) ⟨hc1013,hc1014,True.intro⟩

theorem hc1016 : searchClosed 24 9 {47,53,127,383}=true := close_split (k:=23) (L:=9) (P:={47,53,127,383}) [{47,53,127,383},{47,53,127,383,563},{47,53,127,383,751},{47,53,127,383,761},{47,53,127,383,751,761}] (by decide +kernel) ⟨hc987,hc998,hc1009,hc1012,hc1015,True.intro⟩

theorem hc1017 : searchClosed 24 9 {47,53,127,281,317}=true := by decide +kernel

theorem hc1018 : searchClosed 22 11 {47,53,127,281,383}=true := by decide +kernel

theorem hc1019 : searchClosed 22 11 {47,53,127,281,383,1123}=true := by decide +kernel

theorem hc1020 : searchClosed 22 11 {47,53,127,281,383,1531}=true := by decide +kernel

theorem hc1021 : searchClosed 22 11 {47,53,127,281,383,1123,1531}=true := by decide +kernel

theorem hc1022 : searchClosed 23 10 {47,53,127,281,383}=true := close_split (k:=22) (L:=10) (P:={47,53,127,281,383}) [{47,53,127,281,383},{47,53,127,281,383,1123},{47,53,127,281,383,1531},{47,53,127,281,383,1123,1531}] (by decide +kernel) ⟨hc1018,hc1019,hc1020,hc1021,True.intro⟩

theorem hc1023 : searchClosed 24 9 {47,53,127,281,383}=true := close_split (k:=23) (L:=9) (P:={47,53,127,281,383}) [{47,53,127,281,383}] (by decide +kernel) ⟨hc1022,True.intro⟩

theorem hc1024 : searchClosed 23 10 {47,53,127,317,383}=true := by decide +kernel

theorem hc1025 : searchClosed 23 10 {47,53,127,317,383,751}=true := by decide +kernel

theorem hc1026 : searchClosed 24 9 {47,53,127,317,383}=true := close_split (k:=23) (L:=9) (P:={47,53,127,317,383}) [{47,53,127,317,383},{47,53,127,317,383,751}] (by decide +kernel) ⟨hc1024,hc1025,True.intro⟩

theorem hc1027 : searchClosed 25 8 {47,53,127}=true := close_split (k:=24) (L:=8) (P:={47,53,127}) [{47,53,127},{47,53,127,281},{47,53,127,317},{47,53,127,383},{47,53,127,281,317},{47,53,127,281,383},{47,53,127,317,383}] (by decide +kernel) ⟨hc964,hc973,hc982,hc1016,hc1017,hc1023,hc1026,True.intro⟩

theorem hc1028 : searchClosed 22 11 {47,53,127,191}=true := by decide +kernel

theorem hc1029 : searchClosed 22 11 {47,53,127,191,1523}=true := by decide +kernel

theorem hc1030 : searchClosed 23 10 {47,53,127,191}=true := close_split (k:=22) (L:=10) (P:={47,53,127,191}) [{47,53,127,191},{47,53,127,191,1523}] (by decide +kernel) ⟨hc1028,hc1029,True.intro⟩

theorem hc1031 : searchClosed 23 10 {47,53,127,191,563}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
