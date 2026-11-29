import SeedBudget.SevenTableParts.Part0324

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3408 : searchClosed 50 11 {47,53,127,383,751,1531,1907}=true := by decide +kernel

theorem hc3409 : searchClosed 51 10 {47,53,127,383,751}=true := close_split (k:=50) (L:=10) (P:={47,53,127,383,751}) [{47,53,127,383,751},{47,53,127,383,751,1151},{47,53,127,383,751,1523},{47,53,127,383,751,1531},{47,53,127,383,751,1907},{47,53,127,383,751,1151,1531},{47,53,127,383,751,1523,1531},{47,53,127,383,751,1531,1907}] (by decide +kernel) ⟨hc3401,hc3402,hc3403,hc3404,hc3405,hc3406,hc3407,hc3408,True.intro⟩

theorem hc3410 : searchClosed 50 11 {47,53,127,383,761}=true := by decide +kernel

theorem hc3411 : searchClosed 50 11 {47,53,127,383,761,1531}=true := by decide +kernel

theorem hc3412 : searchClosed 51 10 {47,53,127,383,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,383,761}) [{47,53,127,383,761},{47,53,127,383,761,1531}] (by decide +kernel) ⟨hc3410,hc3411,True.intro⟩

theorem hc3413 : searchClosed 51 10 {47,53,127,383,953}=true := by decide +kernel

theorem hc3414 : searchClosed 50 11 {47,53,127,383,563,761}=true := by decide +kernel

theorem hc3415 : searchClosed 49 12 {47,53,127,383,563,761,1531}=true := by decide +kernel

theorem hc3416 : searchClosed 49 12 {47,53,127,383,563,761,1531,2251}=true := by decide +kernel

theorem hc3417 : searchClosed 49 12 {47,53,127,383,563,761,1531,3061}=true := by decide +kernel

theorem hc3418 : searchClosed 49 12 {47,53,127,383,563,761,1531,3391}=true := by decide +kernel

theorem hc3419 : searchClosed 49 12 {47,53,127,383,563,761,1531,2251,3061}=true := by decide +kernel

theorem hc3420 : searchClosed 49 12 {47,53,127,383,563,761,1531,2251,3391}=true := by decide +kernel

theorem hc3421 : searchClosed 49 12 {47,53,127,383,563,761,1531,3061,3391}=true := by decide +kernel

theorem hc3422 : searchClosed 49 12 {47,53,127,383,563,761,1531,2251,3061,3391}=true := by decide +kernel

theorem hc3423 : searchClosed 50 11 {47,53,127,383,563,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,383,563,761,1531}) [{47,53,127,383,563,761,1531},{47,53,127,383,563,761,1531,2251},{47,53,127,383,563,761,1531,3061},{47,53,127,383,563,761,1531,3391},{47,53,127,383,563,761,1531,2251,3061},{47,53,127,383,563,761,1531,2251,3391},{47,53,127,383,563,761,1531,3061,3391},{47,53,127,383,563,761,1531,2251,3061,3391}] (by decide +kernel) ⟨hc3415,hc3416,hc3417,hc3418,hc3419,hc3420,hc3421,hc3422,True.intro⟩

theorem hc3424 : searchClosed 51 10 {47,53,127,383,563,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,383,563,761}) [{47,53,127,383,563,761},{47,53,127,383,563,761,1531}] (by decide +kernel) ⟨hc3414,hc3423,True.intro⟩

theorem hc3425 : searchClosed 50 11 {47,53,127,383,751,761}=true := by decide +kernel

theorem hc3426 : searchClosed 50 11 {47,53,127,383,751,761,1531}=true := by decide +kernel

theorem hc3427 : searchClosed 51 10 {47,53,127,383,751,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,383,751,761}) [{47,53,127,383,751,761},{47,53,127,383,751,761,1531}] (by decide +kernel) ⟨hc3425,hc3426,True.intro⟩

theorem hc3428 : searchClosed 51 10 {47,53,127,383,751,953}=true := by decide +kernel

theorem hc3429 : searchClosed 52 9 {47,53,127,383}=true := close_split (k:=51) (L:=9) (P:={47,53,127,383}) [{47,53,127,383},{47,53,127,383,563},{47,53,127,383,751},{47,53,127,383,761},{47,53,127,383,953},{47,53,127,383,563,761},{47,53,127,383,751,761},{47,53,127,383,751,953}] (by decide +kernel) ⟨hc3365,hc3400,hc3409,hc3412,hc3413,hc3424,hc3427,hc3428,True.intro⟩

theorem hc3430 : searchClosed 51 10 {47,53,127,431}=true := by decide +kernel

theorem hc3431 : searchClosed 51 10 {47,53,127,431,751}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
