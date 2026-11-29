import SeedBudget.SevenTableParts.Part0495

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5652 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121}=true := by decide +kernel

theorem hc5653 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,10103}=true := by decide +kernel

theorem hc5654 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,12241}=true := by decide +kernel

theorem hc5655 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,10103,12241}=true := by decide +kernel

theorem hc5656 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,6121}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,1531,3061,6121}) [{47,53,127,191,211,383,421,1531,3061,6121},{47,53,127,191,211,383,421,1531,3061,6121,10103},{47,53,127,191,211,383,421,1531,3061,6121,12241},{47,53,127,191,211,383,421,1531,3061,6121,10103,12241}] (by decide +kernel) ⟨hc5652,hc5653,hc5654,hc5655,True.intro⟩

theorem hc5657 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,6143}=true := by decide +kernel

theorem hc5658 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,8191}=true := by decide +kernel

theorem hc5659 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,8191,10103}=true := by decide +kernel

theorem hc5660 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,8191,16381}=true := by decide +kernel

theorem hc5661 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,8191,10103,16381}=true := by decide +kernel

theorem hc5662 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,1531,3061,8191}) [{47,53,127,191,211,383,421,1531,3061,8191},{47,53,127,191,211,383,421,1531,3061,8191,10103},{47,53,127,191,211,383,421,1531,3061,8191,16381},{47,53,127,191,211,383,421,1531,3061,8191,10103,16381}] (by decide +kernel) ⟨hc5658,hc5659,hc5660,hc5661,True.intro⟩

theorem hc5663 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,4583,6121}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
