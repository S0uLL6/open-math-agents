import SeedBudget.SevenTableParts.Part0509

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5724 : searchClosed 47 14 {47,53,127,191,211,383,421,563,8191,16381}=true := by decide +kernel

theorem hc5725 : searchClosed 47 14 {47,53,127,191,211,383,421,563,8191,9007,16381}=true := by decide +kernel

theorem hc5726 : searchClosed 48 13 {47,53,127,191,211,383,421,563,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,563,8191}) [{47,53,127,191,211,383,421,563,8191},{47,53,127,191,211,383,421,563,8191,9007},{47,53,127,191,211,383,421,563,8191,16381},{47,53,127,191,211,383,421,563,8191,9007,16381}] (by decide +kernel) ⟨hc5722,hc5723,hc5724,hc5725,True.intro⟩

theorem hc5727 : searchClosed 49 12 {47,53,127,191,211,383,421,563}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421,563}) [{47,53,127,191,211,383,421,563},{47,53,127,191,211,383,421,563,8191}] (by decide +kernel) ⟨hc5721,hc5726,True.intro⟩

theorem hc5728 : searchClosed 48 13 {47,53,127,191,211,383,421,563,2251}=true := by decide +kernel

theorem hc5729 : searchClosed 47 14 {47,53,127,191,211,383,421,563,2251,8191}=true := by decide +kernel

theorem hc5730 : searchClosed 47 14 {47,53,127,191,211,383,421,563,2251,8191,16381}=true := by decide +kernel

theorem hc5731 : searchClosed 48 13 {47,53,127,191,211,383,421,563,2251,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,563,2251,8191}) [{47,53,127,191,211,383,421,563,2251,8191},{47,53,127,191,211,383,421,563,2251,8191,16381}] (by decide +kernel) ⟨hc5729,hc5730,True.intro⟩

theorem hc5732 : searchClosed 49 12 {47,53,127,191,211,383,421,563,2251}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421,563,2251}) [{47,53,127,191,211,383,421,563,2251},{47,53,127,191,211,383,421,563,2251,8191}] (by decide +kernel) ⟨hc5728,hc5731,True.intro⟩

theorem hc5733 : searchClosed 50 11 {47,53,127,191,211,383,421,563}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,421,563}) [{47,53,127,191,211,383,421,563},{47,53,127,191,211,383,421,563,2251}] (by decide +kernel) ⟨hc5727,hc5732,True.intro⟩

theorem hc5734 : searchClosed 47 14 {47,53,127,191,211,383,421,563,1531}=true := by decide +kernel

theorem hc5735 : searchClosed 46 15 {47,53,127,191,211,383,421,563,1531,9007}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
