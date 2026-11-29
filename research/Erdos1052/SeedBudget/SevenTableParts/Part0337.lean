import SeedBudget.SevenTableParts.Part0336

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3576 : searchClosed 49 12 {47,53,127,191,383,563,1531,2251,3061,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,383,563,1531,2251,3061,3391}) [{47,53,127,191,383,563,1531,2251,3061,3391},{47,53,127,191,383,563,1531,2251,3061,3391,6121},{47,53,127,191,383,563,1531,2251,3061,3391,6781},{47,53,127,191,383,563,1531,2251,3061,3391,8191},{47,53,127,191,383,563,1531,2251,3061,3391,6121,6781},{47,53,127,191,383,563,1531,2251,3061,3391,6121,8191},{47,53,127,191,383,563,1531,2251,3061,3391,6781,8191},{47,53,127,191,383,563,1531,2251,3061,3391,6121,6781,8191}] (by decide +kernel) ⟨hc3568,hc3569,hc3570,hc3571,hc3572,hc3573,hc3574,hc3575,True.intro⟩

theorem hc3577 : searchClosed 50 11 {47,53,127,191,383,563,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,383,563,1531}) [{47,53,127,191,383,563,1531},{47,53,127,191,383,563,1531,2251},{47,53,127,191,383,563,1531,3061},{47,53,127,191,383,563,1531,3391},{47,53,127,191,383,563,1531,2251,3061},{47,53,127,191,383,563,1531,2251,3391},{47,53,127,191,383,563,1531,3061,3391},{47,53,127,191,383,563,1531,2251,3061,3391}] (by decide +kernel) ⟨hc3553,hc3554,hc3555,hc3556,hc3557,hc3558,hc3567,hc3576,True.intro⟩

theorem hc3578 : searchClosed 51 10 {47,53,127,191,383,563}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,383,563}) [{47,53,127,191,383,563},{47,53,127,191,383,563,1531}] (by decide +kernel) ⟨hc3552,hc3577,True.intro⟩

theorem hc3579 : searchClosed 50 11 {47,53,127,191,383,751}=true := by decide +kernel

theorem hc3580 : searchClosed 50 11 {47,53,127,191,383,751,1523}=true := by decide +kernel

theorem hc3581 : searchClosed 49 12 {47,53,127,191,383,751,1531}=true := by decide +kernel

theorem hc3582 : searchClosed 49 12 {47,53,127,191,383,751,1531,2543}=true := by decide +kernel

theorem hc3583 : searchClosed 49 12 {47,53,127,191,383,751,1531,3061}=true := by decide +kernel

theorem hc3584 : searchClosed 49 12 {47,53,127,191,383,751,1531,3391}=true := by decide +kernel

theorem hc3585 : searchClosed 49 12 {47,53,127,191,383,751,1531,2543,3061}=true := by decide +kernel

theorem hc3586 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6007}=true := by decide +kernel

theorem hc3587 : searchClosed 48 13 {47,53,127,191,383,751,1531,3061,3391,4583,6121}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
