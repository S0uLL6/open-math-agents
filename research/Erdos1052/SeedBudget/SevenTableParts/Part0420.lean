import SeedBudget.SevenTableParts.Part0419

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4764 : searchClosed 50 11 {47,53,127,211,281,383,421,761}=true := by decide +kernel

theorem hc4765 : searchClosed 50 11 {47,53,127,211,281,383,421,761,1123}=true := by decide +kernel

theorem hc4766 : searchClosed 49 12 {47,53,127,211,281,383,421,761,1531}=true := by decide +kernel

theorem hc4767 : searchClosed 48 13 {47,53,127,211,281,383,421,761,1531,3061}=true := by decide +kernel

theorem hc4768 : searchClosed 48 13 {47,53,127,211,281,383,421,761,1531,3061,6121}=true := by decide +kernel

theorem hc4769 : searchClosed 48 13 {47,53,127,211,281,383,421,761,1531,3061,8191}=true := by decide +kernel

theorem hc4770 : searchClosed 48 13 {47,53,127,211,281,383,421,761,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4771 : searchClosed 49 12 {47,53,127,211,281,383,421,761,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,761,1531,3061}) [{47,53,127,211,281,383,421,761,1531,3061},{47,53,127,211,281,383,421,761,1531,3061,6121},{47,53,127,211,281,383,421,761,1531,3061,8191},{47,53,127,211,281,383,421,761,1531,3061,6121,8191}] (by decide +kernel) ⟨hc4767,hc4768,hc4769,hc4770,True.intro⟩

theorem hc4772 : searchClosed 50 11 {47,53,127,211,281,383,421,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,421,761,1531}) [{47,53,127,211,281,383,421,761,1531},{47,53,127,211,281,383,421,761,1531,3061}] (by decide +kernel) ⟨hc4766,hc4771,True.intro⟩

theorem hc4773 : searchClosed 48 13 {47,53,127,211,281,383,421,761,1123,1531}=true := by decide +kernel

theorem hc4774 : searchClosed 48 13 {47,53,127,211,281,383,421,761,1123,1531,8191}=true := by decide +kernel

theorem hc4775 : searchClosed 49 12 {47,53,127,211,281,383,421,761,1123,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,761,1123,1531}) [{47,53,127,211,281,383,421,761,1123,1531},{47,53,127,211,281,383,421,761,1123,1531,8191}] (by decide +kernel) ⟨hc4773,hc4774,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
