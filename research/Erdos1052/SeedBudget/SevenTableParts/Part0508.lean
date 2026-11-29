import SeedBudget.SevenTableParts.Part0507

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5700 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,1531,6091,8191}=true := by decide +kernel

theorem hc5701 : searchClosed 49 12 {47,53,127,191,211,383,421,1523,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421,1523,1531}) [{47,53,127,191,211,383,421,1523,1531},{47,53,127,191,211,383,421,1523,1531,6091},{47,53,127,191,211,383,421,1523,1531,8191},{47,53,127,191,211,383,421,1523,1531,6091,8191}] (by decide +kernel) ⟨hc5697,hc5698,hc5699,hc5700,True.intro⟩

theorem hc5702 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,1531,3061}=true := by decide +kernel

theorem hc5703 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,1531,3061,6091}=true := by decide +kernel

theorem hc5704 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,1531,3061,6121}=true := by decide +kernel

theorem hc5705 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,1531,3061,8191}=true := by decide +kernel

theorem hc5706 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,1531,3061,6091,6121}=true := by decide +kernel

theorem hc5707 : searchClosed 48 13 {47,53,127,191,211,383,421,1523,1531,3061,6091,8191}=true := by decide +kernel

theorem hc5708 : searchClosed 47 14 {47,53,127,191,211,383,421,1523,1531,3061,6121,8191}=true := by decide +kernel

theorem hc5709 : searchClosed 47 14 {47,53,127,191,211,383,421,1523,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc5710 : searchClosed 47 14 {47,53,127,191,211,383,421,1523,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc5711 : searchClosed 47 14 {47,53,127,191,211,383,421,1523,1531,3061,6121,8191,12241,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
