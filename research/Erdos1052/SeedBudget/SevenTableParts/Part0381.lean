import SeedBudget.SevenTableParts.Part0380

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4236 : searchClosed 49 12 {47,53,127,211,383,421,563,1523}=true := by decide +kernel

theorem hc4237 : searchClosed 49 12 {47,53,127,211,383,421,563,1523,2251}=true := by decide +kernel

theorem hc4238 : searchClosed 50 11 {47,53,127,211,383,421,563,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,383,421,563,1523}) [{47,53,127,211,383,421,563,1523},{47,53,127,211,383,421,563,1523,2251}] (by decide +kernel) ⟨hc4236,hc4237,True.intro⟩

theorem hc4239 : searchClosed 49 12 {47,53,127,211,383,421,563,1531}=true := by decide +kernel

theorem hc4240 : searchClosed 49 12 {47,53,127,211,383,421,563,1531,2251}=true := by decide +kernel

theorem hc4241 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061}=true := by decide +kernel

theorem hc4242 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,5051}=true := by decide +kernel

theorem hc4243 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,6121}=true := by decide +kernel

theorem hc4244 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,6143}=true := by decide +kernel

theorem hc4245 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,8191}=true := by decide +kernel

theorem hc4246 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,5051,6121}=true := by decide +kernel

theorem hc4247 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,5051,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
