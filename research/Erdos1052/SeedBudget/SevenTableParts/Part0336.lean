import SeedBudget.SevenTableParts.Part0335

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3564 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391,6121,8191}=true := by decide +kernel

theorem hc3565 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391,6781,8191}=true := by decide +kernel

theorem hc3566 : searchClosed 48 13 {47,53,127,191,383,563,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc3567 : searchClosed 49 12 {47,53,127,191,383,563,1531,3061,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,383,563,1531,3061,3391}) [{47,53,127,191,383,563,1531,3061,3391},{47,53,127,191,383,563,1531,3061,3391,6121},{47,53,127,191,383,563,1531,3061,3391,6781},{47,53,127,191,383,563,1531,3061,3391,8191},{47,53,127,191,383,563,1531,3061,3391,6121,6781},{47,53,127,191,383,563,1531,3061,3391,6121,8191},{47,53,127,191,383,563,1531,3061,3391,6781,8191},{47,53,127,191,383,563,1531,3061,3391,6121,6781,8191}] (by decide +kernel) ⟨hc3559,hc3560,hc3561,hc3562,hc3563,hc3564,hc3565,hc3566,True.intro⟩

theorem hc3568 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391}=true := by decide +kernel

theorem hc3569 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391,6121}=true := by decide +kernel

theorem hc3570 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391,6781}=true := by decide +kernel

theorem hc3571 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391,8191}=true := by decide +kernel

theorem hc3572 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391,6121,6781}=true := by decide +kernel

theorem hc3573 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391,6121,8191}=true := by decide +kernel

theorem hc3574 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391,6781,8191}=true := by decide +kernel

theorem hc3575 : searchClosed 48 13 {47,53,127,191,383,563,1531,2251,3061,3391,6121,6781,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
