import SeedBudget.SevenTableParts.Part0476

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5433 : searchClosed 44 17 {47,53,127,191,211,281,383,1123,1531,8191,16381}=true := by decide +kernel

theorem hc5434 : searchClosed 44 17 {47,53,127,191,211,281,383,1123,1531,8191,16381,131071}=true := by decide +kernel

theorem hc5435 : searchClosed 45 16 {47,53,127,191,211,281,383,1123,1531,8191,16381}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,281,383,1123,1531,8191,16381}) [{47,53,127,191,211,281,383,1123,1531,8191,16381},{47,53,127,191,211,281,383,1123,1531,8191,16381,131071}] (by decide +kernel) ⟨hc5433,hc5434,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
