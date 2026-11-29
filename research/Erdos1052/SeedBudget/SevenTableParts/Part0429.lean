import SeedBudget.SevenTableParts.Part0428

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4920 : searchClosed 48 13 {47,53,127,191,211,281,1123,4583}=true := by decide +kernel

theorem hc4921 : searchClosed 48 13 {47,53,127,191,211,281,1123,6143}=true := by decide +kernel

theorem hc4922 : searchClosed 48 13 {47,53,127,191,211,281,1123,6737}=true := by decide +kernel

theorem hc4923 : searchClosed 48 13 {47,53,127,191,211,281,1123,8191}=true := by decide +kernel

theorem hc4924 : searchClosed 48 13 {47,53,127,191,211,281,1123,4583,8191}=true := by decide +kernel

theorem hc4925 : searchClosed 48 13 {47,53,127,191,211,281,1123,6143,8191}=true := by decide +kernel

theorem hc4926 : searchClosed 48 13 {47,53,127,191,211,281,1123,6737,8191}=true := by decide +kernel

theorem hc4927 : searchClosed 49 12 {47,53,127,191,211,281,1123}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,1123}) [{47,53,127,191,211,281,1123},{47,53,127,191,211,281,1123,4583},{47,53,127,191,211,281,1123,6143},{47,53,127,191,211,281,1123,6737},{47,53,127,191,211,281,1123,8191},{47,53,127,191,211,281,1123,4583,8191},{47,53,127,191,211,281,1123,6143,8191},{47,53,127,191,211,281,1123,6737,8191}] (by decide +kernel) ⟨hc4919,hc4920,hc4921,hc4922,hc4923,hc4924,hc4925,hc4926,True.intro⟩

theorem hc4928 : searchClosed 49 12 {47,53,127,191,211,281,1123,2531}=true := by decide +kernel

theorem hc4929 : searchClosed 50 11 {47,53,127,191,211,281,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,1123}) [{47,53,127,191,211,281,1123},{47,53,127,191,211,281,1123,2531}] (by decide +kernel) ⟨hc4927,hc4928,True.intro⟩

theorem hc4930 : searchClosed 48 13 {47,53,127,191,211,281,1523}=true := by decide +kernel

theorem hc4931 : searchClosed 48 13 {47,53,127,191,211,281,1523,6091}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
