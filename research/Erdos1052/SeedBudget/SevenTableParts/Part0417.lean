import SeedBudget.SevenTableParts.Part0416

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4728 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,6091,8191}=true := by decide +kernel

theorem hc4729 : searchClosed 49 12 {47,53,127,211,281,383,421,1523,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1523,1531}) [{47,53,127,211,281,383,421,1523,1531},{47,53,127,211,281,383,421,1523,1531,6091},{47,53,127,211,281,383,421,1523,1531,8191},{47,53,127,211,281,383,421,1523,1531,6091,8191}] (by decide +kernel) ⟨hc4725,hc4726,hc4727,hc4728,True.intro⟩

theorem hc4730 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061}=true := by decide +kernel

theorem hc4731 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061,6091}=true := by decide +kernel

theorem hc4732 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061,6121}=true := by decide +kernel

theorem hc4733 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061,8191}=true := by decide +kernel

theorem hc4734 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc4735 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc4736 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4737 : searchClosed 48 13 {47,53,127,211,281,383,421,1523,1531,3061,6091,6121,8191}=true := by decide +kernel

theorem hc4738 : searchClosed 49 12 {47,53,127,211,281,383,421,1523,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,383,421,1523,1531,3061}) [{47,53,127,211,281,383,421,1523,1531,3061},{47,53,127,211,281,383,421,1523,1531,3061,6091},{47,53,127,211,281,383,421,1523,1531,3061,6121},{47,53,127,211,281,383,421,1523,1531,3061,8191},{47,53,127,211,281,383,421,1523,1531,3061,6091,6121},{47,53,127,211,281,383,421,1523,1531,3061,6091,8191},{47,53,127,211,281,383,421,1523,1531,3061,6121,8191},{47,53,127,211,281,383,421,1523,1531,3061,6091,6121,8191}] (by decide +kernel) ⟨hc4730,hc4731,hc4732,hc4733,hc4734,hc4735,hc4736,hc4737,True.intro⟩

theorem hc4739 : searchClosed 50 11 {47,53,127,211,281,383,421,1523,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,383,421,1523,1531}) [{47,53,127,211,281,383,421,1523,1531},{47,53,127,211,281,383,421,1523,1531,3061}] (by decide +kernel) ⟨hc4729,hc4738,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
