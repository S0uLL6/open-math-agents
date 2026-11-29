import SeedBudget.HalfTableParts.Part046

namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc960 : searchClosed 23 10 {47,53,127,953}=true := by decide +kernel

theorem hc961 : searchClosed 23 10 {47,53,127,563,761}=true := by decide +kernel

theorem hc962 : searchClosed 23 10 {47,53,127,751,761}=true := by decide +kernel

theorem hc963 : searchClosed 23 10 {47,53,127,751,953}=true := by decide +kernel

theorem hc964 : searchClosed 24 9 {47,53,127}=true := close_split (k:=23) (L:=9) (P:={47,53,127}) [{47,53,127},{47,53,127,563},{47,53,127,751},{47,53,127,761},{47,53,127,953},{47,53,127,563,761},{47,53,127,751,761},{47,53,127,751,953}] (by decide +kernel) ⟨hc956,hc957,hc958,hc959,hc960,hc961,hc962,hc963,True.intro⟩

theorem hc965 : searchClosed 22 11 {47,53,127,281}=true := by decide +kernel

theorem hc966 : searchClosed 22 11 {47,53,127,281,1123}=true := by decide +kernel

theorem hc967 : searchClosed 22 11 {47,53,127,281,1523}=true := by decide +kernel

theorem hc968 : searchClosed 22 11 {47,53,127,281,1123,1523}=true := by decide +kernel

theorem hc969 : searchClosed 23 10 {47,53,127,281}=true := close_split (k:=22) (L:=10) (P:={47,53,127,281}) [{47,53,127,281},{47,53,127,281,1123},{47,53,127,281,1523},{47,53,127,281,1123,1523}] (by decide +kernel) ⟨hc965,hc966,hc967,hc968,True.intro⟩

theorem hc970 : searchClosed 22 11 {47,53,127,281,761}=true := by decide +kernel

theorem hc971 : searchClosed 22 11 {47,53,127,281,761,1123}=true := by decide +kernel

theorem hc972 : searchClosed 23 10 {47,53,127,281,761}=true := close_split (k:=22) (L:=10) (P:={47,53,127,281,761}) [{47,53,127,281,761},{47,53,127,281,761,1123}] (by decide +kernel) ⟨hc970,hc971,True.intro⟩

theorem hc973 : searchClosed 24 9 {47,53,127,281}=true := close_split (k:=23) (L:=9) (P:={47,53,127,281}) [{47,53,127,281},{47,53,127,281,761}] (by decide +kernel) ⟨hc969,hc972,True.intro⟩

theorem hc974 : searchClosed 23 10 {47,53,127,317}=true := by decide +kernel

theorem hc975 : searchClosed 23 10 {47,53,127,317,563}=true := by decide +kernel

theorem hc976 : searchClosed 22 11 {47,53,127,317,751}=true := by decide +kernel

theorem hc977 : searchClosed 22 11 {47,53,127,317,751,1523}=true := by decide +kernel

theorem hc978 : searchClosed 22 11 {47,53,127,317,751,1901}=true := by decide +kernel

theorem hc979 : searchClosed 23 10 {47,53,127,317,751}=true := close_split (k:=22) (L:=10) (P:={47,53,127,317,751}) [{47,53,127,317,751},{47,53,127,317,751,1523},{47,53,127,317,751,1901}] (by decide +kernel) ⟨hc976,hc977,hc978,True.intro⟩

theorem hc980 : searchClosed 23 10 {47,53,127,317,761}=true := by decide +kernel

theorem hc981 : searchClosed 23 10 {47,53,127,317,751,761}=true := by decide +kernel

theorem hc982 : searchClosed 24 9 {47,53,127,317}=true := close_split (k:=23) (L:=9) (P:={47,53,127,317}) [{47,53,127,317},{47,53,127,317,563},{47,53,127,317,751},{47,53,127,317,761},{47,53,127,317,751,761}] (by decide +kernel) ⟨hc974,hc975,hc979,hc980,hc981,True.intro⟩

theorem hc983 : searchClosed 22 11 {47,53,127,383}=true := by decide +kernel
end HalfForest
end Erdos1052SeedBudget
