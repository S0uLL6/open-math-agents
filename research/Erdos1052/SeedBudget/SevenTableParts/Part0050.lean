import SeedBudget.SevenTableParts.Part0049

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc972 : searchClosed 52 9 {47,71,127,191,283}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,283}) [{47,71,127,191,283},{47,71,127,191,283,563},{47,71,127,191,283,751},{47,71,127,191,283,761},{47,71,127,191,283,863},{47,71,127,191,283,563,761},{47,71,127,191,283,751,761},{47,71,127,191,283,751,863}] (by decide +kernel) ⟨hc952,hc958,hc966,hc967,hc968,hc969,hc970,hc971,True.intro⟩

theorem hc973 : searchClosed 50 11 {47,71,127,191,383}=true := by decide +kernel

theorem hc974 : searchClosed 50 11 {47,71,127,191,383,1151}=true := by decide +kernel

theorem hc975 : searchClosed 50 11 {47,71,127,191,383,1277}=true := by decide +kernel

theorem hc976 : searchClosed 50 11 {47,71,127,191,383,1523}=true := by decide +kernel

theorem hc977 : searchClosed 50 11 {47,71,127,191,383,1531}=true := by decide +kernel

theorem hc978 : searchClosed 50 11 {47,71,127,191,383,1151,1531}=true := by decide +kernel

theorem hc979 : searchClosed 50 11 {47,71,127,191,383,1277,1531}=true := by decide +kernel

theorem hc980 : searchClosed 50 11 {47,71,127,191,383,1523,1531}=true := by decide +kernel

theorem hc981 : searchClosed 51 10 {47,71,127,191,383}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,383}) [{47,71,127,191,383},{47,71,127,191,383,1151},{47,71,127,191,383,1277},{47,71,127,191,383,1523},{47,71,127,191,383,1531},{47,71,127,191,383,1151,1531},{47,71,127,191,383,1277,1531},{47,71,127,191,383,1523,1531}] (by decide +kernel) ⟨hc973,hc974,hc975,hc976,hc977,hc978,hc979,hc980,True.intro⟩

theorem hc982 : searchClosed 50 11 {47,71,127,191,383,563}=true := by decide +kernel

theorem hc983 : searchClosed 50 11 {47,71,127,191,383,563,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
