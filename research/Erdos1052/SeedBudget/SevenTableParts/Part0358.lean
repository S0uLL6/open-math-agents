import SeedBudget.SevenTableParts.Part0357

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3840 : searchClosed 51 10 {47,53,127,211,383}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383}) [{47,53,127,211,383},{47,53,127,211,383,1151},{47,53,127,211,383,1523},{47,53,127,211,383,1531},{47,53,127,211,383,1151,1531},{47,53,127,211,383,1523,1531}] (by decide +kernel) ⟨hc3834,hc3835,hc3836,hc3837,hc3838,hc3839,True.intro⟩

theorem hc3841 : searchClosed 50 11 {47,53,127,211,383,563}=true := by decide +kernel

theorem hc3842 : searchClosed 50 11 {47,53,127,211,383,563,1523}=true := by decide +kernel

theorem hc3843 : searchClosed 49 12 {47,53,127,211,383,563,1531}=true := by decide +kernel

theorem hc3844 : searchClosed 49 12 {47,53,127,211,383,563,1531,2251}=true := by decide +kernel

theorem hc3845 : searchClosed 49 12 {47,53,127,211,383,563,1531,2531}=true := by decide +kernel

theorem hc3846 : searchClosed 49 12 {47,53,127,211,383,563,1531,3061}=true := by decide +kernel

theorem hc3847 : searchClosed 49 12 {47,53,127,211,383,563,1531,2251,2531}=true := by decide +kernel

theorem hc3848 : searchClosed 49 12 {47,53,127,211,383,563,1531,2251,3061}=true := by decide +kernel

theorem hc3849 : searchClosed 49 12 {47,53,127,211,383,563,1531,2531,3061}=true := by decide +kernel

theorem hc3850 : searchClosed 49 12 {47,53,127,211,383,563,1531,2251,2531,3061}=true := by decide +kernel

theorem hc3851 : searchClosed 50 11 {47,53,127,211,383,563,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,563,1531}) [{47,53,127,211,383,563,1531},{47,53,127,211,383,563,1531,2251},{47,53,127,211,383,563,1531,2531},{47,53,127,211,383,563,1531,3061},{47,53,127,211,383,563,1531,2251,2531},{47,53,127,211,383,563,1531,2251,3061},{47,53,127,211,383,563,1531,2531,3061},{47,53,127,211,383,563,1531,2251,2531,3061}] (by decide +kernel) ⟨hc3843,hc3844,hc3845,hc3846,hc3847,hc3848,hc3849,hc3850,True.intro⟩

theorem hc3852 : searchClosed 49 12 {47,53,127,211,383,563,1523,1531}=true := by decide +kernel

theorem hc3853 : searchClosed 49 12 {47,53,127,211,383,563,1523,1531,2251}=true := by decide +kernel

theorem hc3854 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,3061,6091}=true := by decide +kernel

theorem hc3855 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,3061,6121}=true := by decide +kernel

theorem hc3856 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,3061,8191}=true := by decide +kernel

theorem hc3857 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc3858 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc3859 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc3860 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,3061,6091,6121,8191}=true := by decide +kernel

theorem hc3861 : searchClosed 49 12 {47,53,127,211,383,563,1523,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,563,1523,1531,3061}) [{47,53,127,211,383,563,1523,1531,3061,6091},{47,53,127,211,383,563,1523,1531,3061,6121},{47,53,127,211,383,563,1523,1531,3061,8191},{47,53,127,211,383,563,1523,1531,3061,6091,6121},{47,53,127,211,383,563,1523,1531,3061,6091,8191},{47,53,127,211,383,563,1523,1531,3061,6121,8191},{47,53,127,211,383,563,1523,1531,3061,6091,6121,8191}] (by decide +kernel) ⟨hc3854,hc3855,hc3856,hc3857,hc3858,hc3859,hc3860,True.intro⟩

theorem hc3862 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061}=true := by decide +kernel

theorem hc3863 : searchClosed 48 13 {47,53,127,211,383,563,1523,1531,2251,3061,6091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
