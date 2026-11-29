import SeedBudget.SevenTableParts.Part0373

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4104 : searchClosed 48 13 {47,53,127,211,281,421,1523,5051}=true := by decide +kernel

theorem hc4105 : searchClosed 48 13 {47,53,127,211,281,421,1523,6091}=true := by decide +kernel

theorem hc4106 : searchClosed 48 13 {47,53,127,211,281,421,1523,6143}=true := by decide +kernel

theorem hc4107 : searchClosed 48 13 {47,53,127,211,281,421,1523,8191}=true := by decide +kernel

theorem hc4108 : searchClosed 48 13 {47,53,127,211,281,421,1523,5051,6091}=true := by decide +kernel

theorem hc4109 : searchClosed 48 13 {47,53,127,211,281,421,1523,5051,8191}=true := by decide +kernel

theorem hc4110 : searchClosed 48 13 {47,53,127,211,281,421,1523,6091,6143}=true := by decide +kernel

theorem hc4111 : searchClosed 48 13 {47,53,127,211,281,421,1523,6091,8191}=true := by decide +kernel

theorem hc4112 : searchClosed 48 13 {47,53,127,211,281,421,1523,6143,8191}=true := by decide +kernel

theorem hc4113 : searchClosed 48 13 {47,53,127,211,281,421,1523,5051,6091,8191}=true := by decide +kernel

theorem hc4114 : searchClosed 48 13 {47,53,127,211,281,421,1523,6091,6143,8191}=true := by decide +kernel

theorem hc4115 : searchClosed 49 12 {47,53,127,211,281,421,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,421,1523}) [{47,53,127,211,281,421,1523},{47,53,127,211,281,421,1523,5051},{47,53,127,211,281,421,1523,6091},{47,53,127,211,281,421,1523,6143},{47,53,127,211,281,421,1523,8191},{47,53,127,211,281,421,1523,5051,6091},{47,53,127,211,281,421,1523,5051,8191},{47,53,127,211,281,421,1523,6091,6143},{47,53,127,211,281,421,1523,6091,8191},{47,53,127,211,281,421,1523,6143,8191},{47,53,127,211,281,421,1523,5051,6091,8191},{47,53,127,211,281,421,1523,6091,6143,8191}] (by decide +kernel) ⟨hc4103,hc4104,hc4105,hc4106,hc4107,hc4108,hc4109,hc4110,hc4111,hc4112,hc4113,hc4114,True.intro⟩

theorem hc4116 : searchClosed 49 12 {47,53,127,211,281,421,1523,3371}=true := by decide +kernel

theorem hc4117 : searchClosed 50 11 {47,53,127,211,281,421,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,421,1523}) [{47,53,127,211,281,421,1523},{47,53,127,211,281,421,1523,3371}] (by decide +kernel) ⟨hc4115,hc4116,True.intro⟩

theorem hc4118 : searchClosed 50 11 {47,53,127,211,281,421,1123,1151}=true := by decide +kernel

theorem hc4119 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523}=true := by decide +kernel

theorem hc4120 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,5051}=true := by decide +kernel

theorem hc4121 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6091}=true := by decide +kernel

theorem hc4122 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6143}=true := by decide +kernel

theorem hc4123 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6737}=true := by decide +kernel

theorem hc4124 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,8191}=true := by decide +kernel

theorem hc4125 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,5051,6091}=true := by decide +kernel

theorem hc4126 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,5051,8191}=true := by decide +kernel

theorem hc4127 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6091,6143}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
