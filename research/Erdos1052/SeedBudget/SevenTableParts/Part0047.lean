import SeedBudget.SevenTableParts.Part0046

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc936 : searchClosed 50 11 {47,71,127,191,281,1523}=true := by decide +kernel

theorem hc937 : searchClosed 50 11 {47,71,127,191,281,1123,1151}=true := by decide +kernel

theorem hc938 : searchClosed 50 11 {47,71,127,191,281,1123,1277}=true := by decide +kernel

theorem hc939 : searchClosed 50 11 {47,71,127,191,281,1123,1523}=true := by decide +kernel

theorem hc940 : searchClosed 51 10 {47,71,127,191,281}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,281}) [{47,71,127,191,281},{47,71,127,191,281,1123},{47,71,127,191,281,1151},{47,71,127,191,281,1277},{47,71,127,191,281,1523},{47,71,127,191,281,1123,1151},{47,71,127,191,281,1123,1277},{47,71,127,191,281,1123,1523}] (by decide +kernel) ⟨hc932,hc933,hc934,hc935,hc936,hc937,hc938,hc939,True.intro⟩

theorem hc941 : searchClosed 50 11 {47,71,127,191,281,761}=true := by decide +kernel

theorem hc942 : searchClosed 50 11 {47,71,127,191,281,761,1123}=true := by decide +kernel

theorem hc943 : searchClosed 51 10 {47,71,127,191,281,761}=true := close_split (k:=50) (L:=10) (P:={47,71,127,191,281,761}) [{47,71,127,191,281,761},{47,71,127,191,281,761,1123}] (by decide +kernel) ⟨hc941,hc942,True.intro⟩

theorem hc944 : searchClosed 52 9 {47,71,127,191,281}=true := close_split (k:=51) (L:=9) (P:={47,71,127,191,281}) [{47,71,127,191,281},{47,71,127,191,281,761}] (by decide +kernel) ⟨hc940,hc943,True.intro⟩

theorem hc945 : searchClosed 50 11 {47,71,127,191,283}=true := by decide +kernel

theorem hc946 : searchClosed 50 11 {47,71,127,191,283,1151}=true := by decide +kernel

theorem hc947 : searchClosed 50 11 {47,71,127,191,283,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
