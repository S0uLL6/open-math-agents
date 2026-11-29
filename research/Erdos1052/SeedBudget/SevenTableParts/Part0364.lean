import SeedBudget.SevenTableParts.Part0363

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3924 : searchClosed 50 11 {47,53,127,211,383,761,1531}=true := by decide +kernel

theorem hc3925 : searchClosed 51 10 {47,53,127,211,383,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383,761}) [{47,53,127,211,383,761},{47,53,127,211,383,761,1531}] (by decide +kernel) ⟨hc3923,hc3924,True.intro⟩

theorem hc3926 : searchClosed 50 11 {47,53,127,211,383,563,761}=true := by decide +kernel

theorem hc3927 : searchClosed 49 12 {47,53,127,211,383,563,761,1531}=true := by decide +kernel

theorem hc3928 : searchClosed 49 12 {47,53,127,211,383,563,761,1531,2251}=true := by decide +kernel

theorem hc3929 : searchClosed 49 12 {47,53,127,211,383,563,761,1531,3061}=true := by decide +kernel

theorem hc3930 : searchClosed 49 12 {47,53,127,211,383,563,761,1531,2251,3061}=true := by decide +kernel

theorem hc3931 : searchClosed 50 11 {47,53,127,211,383,563,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,563,761,1531}) [{47,53,127,211,383,563,761,1531},{47,53,127,211,383,563,761,1531,2251},{47,53,127,211,383,563,761,1531,3061},{47,53,127,211,383,563,761,1531,2251,3061}] (by decide +kernel) ⟨hc3927,hc3928,hc3929,hc3930,True.intro⟩

theorem hc3932 : searchClosed 51 10 {47,53,127,211,383,563,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,383,563,761}) [{47,53,127,211,383,563,761},{47,53,127,211,383,563,761,1531}] (by decide +kernel) ⟨hc3926,hc3931,True.intro⟩

theorem hc3933 : searchClosed 50 11 {47,53,127,211,383,751,761}=true := by decide +kernel

theorem hc3934 : searchClosed 49 12 {47,53,127,211,383,751,761,1531}=true := by decide +kernel

theorem hc3935 : searchClosed 49 12 {47,53,127,211,383,751,761,1531,2531}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
