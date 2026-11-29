import SeedBudget.SevenTableParts.Part0375

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4152 : searchClosed 52 9 {47,53,127,211,281,421}=true := close_split (k:=51) (L:=9) (P:={47,53,127,211,281,421}) [{47,53,127,211,281,421},{47,53,127,211,281,421,761}] (by decide +kernel) ⟨hc4137,hc4151,True.intro⟩

theorem hc4153 : searchClosed 50 11 {47,53,127,211,383,421}=true := by decide +kernel

theorem hc4154 : searchClosed 50 11 {47,53,127,211,383,421,1151}=true := by decide +kernel

theorem hc4155 : searchClosed 49 12 {47,53,127,211,383,421,1523}=true := by decide +kernel

theorem hc4156 : searchClosed 49 12 {47,53,127,211,383,421,1523,2297}=true := by decide +kernel

theorem hc4157 : searchClosed 50 11 {47,53,127,211,383,421,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,1523}) [{47,53,127,211,383,421,1523},{47,53,127,211,383,421,1523,2297}] (by decide +kernel) ⟨hc4155,hc4156,True.intro⟩

theorem hc4158 : searchClosed 49 12 {47,53,127,211,383,421,1531}=true := by decide +kernel

theorem hc4159 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,5051}=true := by decide +kernel

theorem hc4160 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,6121}=true := by decide +kernel

theorem hc4161 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,6143}=true := by decide +kernel

theorem hc4162 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,7577}=true := by decide +kernel

theorem hc4163 : searchClosed 48 13 {47,53,127,211,383,421,1531,3061,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
