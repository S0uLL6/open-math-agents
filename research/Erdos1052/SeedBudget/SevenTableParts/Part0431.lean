import SeedBudget.SevenTableParts.Part0430

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4944 : searchClosed 50 11 {47,53,127,191,211,281,761,1123}=true := by decide +kernel

theorem hc4945 : searchClosed 51 10 {47,53,127,191,211,281,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,281,761}) [{47,53,127,191,211,281,761},{47,53,127,191,211,281,761,1123}] (by decide +kernel) ⟨hc4943,hc4944,True.intro⟩

theorem hc4946 : searchClosed 52 9 {47,53,127,191,211,281}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,211,281}) [{47,53,127,191,211,281},{47,53,127,191,211,281,761}] (by decide +kernel) ⟨hc4942,hc4945,True.intro⟩

theorem hc4947 : searchClosed 49 12 {47,53,127,191,211,383}=true := by decide +kernel

theorem hc4948 : searchClosed 49 12 {47,53,127,191,211,383,2297}=true := by decide +kernel

theorem hc4949 : searchClosed 49 12 {47,53,127,191,211,383,2531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
