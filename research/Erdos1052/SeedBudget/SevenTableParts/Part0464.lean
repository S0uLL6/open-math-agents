import SeedBudget.SevenTableParts.Part0463

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5292 : searchClosed 49 12 {47,53,127,191,211,421,751,1151}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,421,751,1151}) [{47,53,127,191,211,421,751,1151},{47,53,127,191,211,421,751,1151,4603},{47,53,127,191,211,421,751,1151,6007},{47,53,127,191,211,421,751,1151,8191},{47,53,127,191,211,421,751,1151,4603,6007},{47,53,127,191,211,421,751,1151,4603,8191},{47,53,127,191,211,421,751,1151,6007,8191},{47,53,127,191,211,421,751,1151,4603,6007,8191}] (by decide +kernel) ⟨hc5284,hc5285,hc5286,hc5287,hc5288,hc5289,hc5290,hc5291,True.intro⟩

theorem hc5293 : searchClosed 50 11 {47,53,127,191,211,421,751,1151}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,421,751,1151}) [{47,53,127,191,211,421,751,1151}] (by decide +kernel) ⟨hc5292,True.intro⟩

theorem hc5294 : searchClosed 48 13 {47,53,127,191,211,421,751,1523}=true := by decide +kernel

theorem hc5295 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,4583}=true := by decide +kernel

theorem hc5296 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,5051}=true := by decide +kernel

theorem hc5297 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6007}=true := by decide +kernel

theorem hc5298 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6091}=true := by decide +kernel

theorem hc5299 : searchClosed 48 13 {47,53,127,191,211,421,751,1523,6143}=true := by decide +kernel

theorem hc5300 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191}=true := by decide +kernel

theorem hc5301 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191,9011}=true := by decide +kernel

theorem hc5302 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191,9137}=true := by decide +kernel

theorem hc5303 : searchClosed 47 14 {47,53,127,191,211,421,751,1523,8191,10103}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
