import SeedBudget.SevenTableParts.Part0504

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5688 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,5051,6121,8191,12241,16381}=true := by decide +kernel

theorem hc5689 : searchClosed 48 13 {47,53,127,191,211,383,421,1531,3061,5051,6121,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,1531,3061,5051,6121,8191}) [{47,53,127,191,211,383,421,1531,3061,5051,6121,8191},{47,53,127,191,211,383,421,1531,3061,5051,6121,8191,12241},{47,53,127,191,211,383,421,1531,3061,5051,6121,8191,16381},{47,53,127,191,211,383,421,1531,3061,5051,6121,8191,12241,16381}] (by decide +kernel) ⟨hc5685,hc5686,hc5687,hc5688,True.intro⟩

theorem hc5690 : searchClosed 47 14 {47,53,127,191,211,383,421,1531,3061,6121,6143,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
