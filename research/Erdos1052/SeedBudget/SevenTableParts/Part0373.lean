import SeedBudget.SevenTableParts.Part0372

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4080 : searchClosed 48 13 {47,53,127,211,281,421,5051,6143,8191}=true := by decide +kernel

theorem hc4081 : searchClosed 49 12 {47,53,127,211,281,421}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,421}) [{47,53,127,211,281,421,5051},{47,53,127,211,281,421,6143},{47,53,127,211,281,421,7577},{47,53,127,211,281,421,8191},{47,53,127,211,281,421,5051,6143},{47,53,127,211,281,421,5051,8191},{47,53,127,211,281,421,6143,8191},{47,53,127,211,281,421,7577,8191},{47,53,127,211,281,421,5051,6143,8191}] (by decide +kernel) ⟨hc4072,hc4073,hc4074,hc4075,hc4076,hc4077,hc4078,hc4079,hc4080,True.intro⟩

theorem hc4082 : searchClosed 49 12 {47,53,127,211,281,421,3371}=true := by decide +kernel

theorem hc4083 : searchClosed 50 11 {47,53,127,211,281,421}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,421}) [{47,53,127,211,281,421},{47,53,127,211,281,421,3371}] (by decide +kernel) ⟨hc4081,hc4082,True.intro⟩

theorem hc4084 : searchClosed 48 13 {47,53,127,211,281,421,1123}=true := by decide +kernel

theorem hc4085 : searchClosed 48 13 {47,53,127,211,281,421,1123,5051}=true := by decide +kernel

theorem hc4086 : searchClosed 48 13 {47,53,127,211,281,421,1123,6143}=true := by decide +kernel

theorem hc4087 : searchClosed 48 13 {47,53,127,211,281,421,1123,6737}=true := by decide +kernel

theorem hc4088 : searchClosed 48 13 {47,53,127,211,281,421,1123,7577}=true := by decide +kernel

theorem hc4089 : searchClosed 48 13 {47,53,127,211,281,421,1123,8191}=true := by decide +kernel

theorem hc4090 : searchClosed 48 13 {47,53,127,211,281,421,1123,5051,6143}=true := by decide +kernel

theorem hc4091 : searchClosed 48 13 {47,53,127,211,281,421,1123,5051,6737}=true := by decide +kernel

theorem hc4092 : searchClosed 48 13 {47,53,127,211,281,421,1123,5051,8191}=true := by decide +kernel

theorem hc4093 : searchClosed 48 13 {47,53,127,211,281,421,1123,6143,6737}=true := by decide +kernel

theorem hc4094 : searchClosed 48 13 {47,53,127,211,281,421,1123,6143,8191}=true := by decide +kernel

theorem hc4095 : searchClosed 48 13 {47,53,127,211,281,421,1123,6737,8191}=true := by decide +kernel

theorem hc4096 : searchClosed 48 13 {47,53,127,211,281,421,1123,7577,8191}=true := by decide +kernel

theorem hc4097 : searchClosed 48 13 {47,53,127,211,281,421,1123,5051,6143,8191}=true := by decide +kernel

theorem hc4098 : searchClosed 48 13 {47,53,127,211,281,421,1123,5051,6737,8191}=true := by decide +kernel

theorem hc4099 : searchClosed 48 13 {47,53,127,211,281,421,1123,6143,6737,8191}=true := by decide +kernel

theorem hc4100 : searchClosed 49 12 {47,53,127,211,281,421,1123}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,421,1123}) [{47,53,127,211,281,421,1123},{47,53,127,211,281,421,1123,5051},{47,53,127,211,281,421,1123,6143},{47,53,127,211,281,421,1123,6737},{47,53,127,211,281,421,1123,7577},{47,53,127,211,281,421,1123,8191},{47,53,127,211,281,421,1123,5051,6143},{47,53,127,211,281,421,1123,5051,6737},{47,53,127,211,281,421,1123,5051,8191},{47,53,127,211,281,421,1123,6143,6737},{47,53,127,211,281,421,1123,6143,8191},{47,53,127,211,281,421,1123,6737,8191},{47,53,127,211,281,421,1123,7577,8191},{47,53,127,211,281,421,1123,5051,6143,8191},{47,53,127,211,281,421,1123,5051,6737,8191},{47,53,127,211,281,421,1123,6143,6737,8191}] (by decide +kernel) ⟨hc4084,hc4085,hc4086,hc4087,hc4088,hc4089,hc4090,hc4091,hc4092,hc4093,hc4094,hc4095,hc4096,hc4097,hc4098,hc4099,True.intro⟩

theorem hc4101 : searchClosed 50 11 {47,53,127,211,281,421,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,421,1123}) [{47,53,127,211,281,421,1123}] (by decide +kernel) ⟨hc4100,True.intro⟩

theorem hc4102 : searchClosed 50 11 {47,53,127,211,281,421,1151}=true := by decide +kernel

theorem hc4103 : searchClosed 48 13 {47,53,127,211,281,421,1523}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
