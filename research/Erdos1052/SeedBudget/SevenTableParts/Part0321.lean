import SeedBudget.SevenTableParts.Part0320

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3336 : searchClosed 52 9 {47,53,127,281}=true := close_split (k:=51) (L:=9) (P:={47,53,127,281}) [{47,53,127,281},{47,53,127,281,761},{47,53,127,281,953}] (by decide +kernel) ⟨hc3331,hc3334,hc3335,True.intro⟩

theorem hc3337 : searchClosed 50 11 {47,53,127,317}=true := by decide +kernel

theorem hc3338 : searchClosed 50 11 {47,53,127,317,1151}=true := by decide +kernel

theorem hc3339 : searchClosed 50 11 {47,53,127,317,1523}=true := by decide +kernel

theorem hc3340 : searchClosed 50 11 {47,53,127,317,1901}=true := by decide +kernel

theorem hc3341 : searchClosed 50 11 {47,53,127,317,1523,1901}=true := by decide +kernel

theorem hc3342 : searchClosed 51 10 {47,53,127,317}=true := close_split (k:=50) (L:=10) (P:={47,53,127,317}) [{47,53,127,317},{47,53,127,317,1151},{47,53,127,317,1523},{47,53,127,317,1901},{47,53,127,317,1523,1901}] (by decide +kernel) ⟨hc3337,hc3338,hc3339,hc3340,hc3341,True.intro⟩

theorem hc3343 : searchClosed 50 11 {47,53,127,317,563}=true := by decide +kernel

theorem hc3344 : searchClosed 50 11 {47,53,127,317,563,1523}=true := by decide +kernel

theorem hc3345 : searchClosed 50 11 {47,53,127,317,563,1901}=true := by decide +kernel

theorem hc3346 : searchClosed 51 10 {47,53,127,317,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,317,563}) [{47,53,127,317,563},{47,53,127,317,563,1523},{47,53,127,317,563,1901}] (by decide +kernel) ⟨hc3343,hc3344,hc3345,True.intro⟩

theorem hc3347 : searchClosed 50 11 {47,53,127,317,751}=true := by decide +kernel

theorem hc3348 : searchClosed 50 11 {47,53,127,317,751,1151}=true := by decide +kernel

theorem hc3349 : searchClosed 50 11 {47,53,127,317,751,1523}=true := by decide +kernel

theorem hc3350 : searchClosed 50 11 {47,53,127,317,751,1901}=true := by decide +kernel

theorem hc3351 : searchClosed 50 11 {47,53,127,317,751,1523,1901}=true := by decide +kernel

theorem hc3352 : searchClosed 51 10 {47,53,127,317,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,317,751}) [{47,53,127,317,751},{47,53,127,317,751,1151},{47,53,127,317,751,1523},{47,53,127,317,751,1901},{47,53,127,317,751,1523,1901}] (by decide +kernel) ⟨hc3347,hc3348,hc3349,hc3350,hc3351,True.intro⟩

theorem hc3353 : searchClosed 51 10 {47,53,127,317,761}=true := by decide +kernel

theorem hc3354 : searchClosed 51 10 {47,53,127,317,563,761}=true := by decide +kernel

theorem hc3355 : searchClosed 51 10 {47,53,127,317,751,761}=true := by decide +kernel

theorem hc3356 : searchClosed 52 9 {47,53,127,317}=true := close_split (k:=51) (L:=9) (P:={47,53,127,317}) [{47,53,127,317},{47,53,127,317,563},{47,53,127,317,751},{47,53,127,317,761},{47,53,127,317,563,761},{47,53,127,317,751,761}] (by decide +kernel) ⟨hc3342,hc3346,hc3352,hc3353,hc3354,hc3355,True.intro⟩

theorem hc3357 : searchClosed 50 11 {47,53,127,383}=true := by decide +kernel

theorem hc3358 : searchClosed 50 11 {47,53,127,383,1151}=true := by decide +kernel

theorem hc3359 : searchClosed 50 11 {47,53,127,383,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
