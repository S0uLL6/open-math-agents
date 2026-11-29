import SeedBudget.SevenTableParts.Part0482

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5496 : searchClosed 50 11 {47,53,127,191,211,281,421}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,421}) [{47,53,127,191,211,281,421},{47,53,127,191,211,281,421,3371}] (by decide +kernel) ⟨hc5492,hc5495,True.intro⟩

theorem hc5497 : searchClosed 48 13 {47,53,127,191,211,281,421,1123}=true := by decide +kernel

theorem hc5498 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,4583}=true := by decide +kernel

theorem hc5499 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,5051}=true := by decide +kernel

theorem hc5500 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,6143}=true := by decide +kernel

theorem hc5501 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,6737}=true := by decide +kernel

theorem hc5502 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,8191}=true := by decide +kernel

theorem hc5503 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,8191,10103}=true := by decide +kernel

theorem hc5504 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,8191,16381}=true := by decide +kernel

theorem hc5505 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,8191,10103,16381}=true := by decide +kernel

theorem hc5506 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,421,1123,8191}) [{47,53,127,191,211,281,421,1123,8191},{47,53,127,191,211,281,421,1123,8191,10103},{47,53,127,191,211,281,421,1123,8191,16381},{47,53,127,191,211,281,421,1123,8191,10103,16381}] (by decide +kernel) ⟨hc5502,hc5503,hc5504,hc5505,True.intro⟩

theorem hc5507 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,4583,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
