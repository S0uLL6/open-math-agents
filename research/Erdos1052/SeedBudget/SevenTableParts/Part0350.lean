import SeedBudget.SevenTableParts.Part0349

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3744 : searchClosed 52 9 {47,53,127,191,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,383}) [{47,53,127,191,383},{47,53,127,191,383,563},{47,53,127,191,383,751},{47,53,127,191,383,761},{47,53,127,191,383,751,761}] (by decide +kernel) ⟨hc3551,hc3578,hc3691,hc3694,hc3743,True.intro⟩

theorem hc3745 : searchClosed 50 11 {47,53,127,191,281,317}=true := by decide +kernel

theorem hc3746 : searchClosed 50 11 {47,53,127,191,281,317,1123}=true := by decide +kernel

theorem hc3747 : searchClosed 51 10 {47,53,127,191,281,317}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,281,317}) [{47,53,127,191,281,317},{47,53,127,191,281,317,1123}] (by decide +kernel) ⟨hc3745,hc3746,True.intro⟩

theorem hc3748 : searchClosed 52 9 {47,53,127,191,281,317}=true := close_split (k:=51) (L:=9) (P:={47,53,127,191,281,317}) [{47,53,127,191,281,317}] (by decide +kernel) ⟨hc3747,True.intro⟩

theorem hc3749 : searchClosed 49 12 {47,53,127,191,281,383}=true := by decide +kernel

theorem hc3750 : searchClosed 49 12 {47,53,127,191,281,383,3391}=true := by decide +kernel

theorem hc3751 : searchClosed 50 11 {47,53,127,191,281,383}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,281,383}) [{47,53,127,191,281,383},{47,53,127,191,281,383,3391}] (by decide +kernel) ⟨hc3749,hc3750,True.intro⟩

theorem hc3752 : searchClosed 49 12 {47,53,127,191,281,383,1123}=true := by decide +kernel

theorem hc3753 : searchClosed 49 12 {47,53,127,191,281,383,1123,3391}=true := by decide +kernel

theorem hc3754 : searchClosed 50 11 {47,53,127,191,281,383,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,281,383,1123}) [{47,53,127,191,281,383,1123},{47,53,127,191,281,383,1123,3391}] (by decide +kernel) ⟨hc3752,hc3753,True.intro⟩

theorem hc3755 : searchClosed 49 12 {47,53,127,191,281,383,1531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
