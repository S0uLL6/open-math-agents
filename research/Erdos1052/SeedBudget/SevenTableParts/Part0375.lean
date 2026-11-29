import SeedBudget.SevenTableParts.Part0374

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4128 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6091,6737}=true := by decide +kernel

theorem hc4129 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6091,8191}=true := by decide +kernel

theorem hc4130 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6143,8191}=true := by decide +kernel

theorem hc4131 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6737,8191}=true := by decide +kernel

theorem hc4132 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,5051,6091,8191}=true := by decide +kernel

theorem hc4133 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6091,6143,8191}=true := by decide +kernel

theorem hc4134 : searchClosed 48 13 {47,53,127,211,281,421,1123,1523,6091,6737,8191}=true := by decide +kernel

theorem hc4135 : searchClosed 49 12 {47,53,127,211,281,421,1123,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,421,1123,1523}) [{47,53,127,211,281,421,1123,1523},{47,53,127,211,281,421,1123,1523,5051},{47,53,127,211,281,421,1123,1523,6091},{47,53,127,211,281,421,1123,1523,6143},{47,53,127,211,281,421,1123,1523,6737},{47,53,127,211,281,421,1123,1523,8191},{47,53,127,211,281,421,1123,1523,5051,6091},{47,53,127,211,281,421,1123,1523,5051,8191},{47,53,127,211,281,421,1123,1523,6091,6143},{47,53,127,211,281,421,1123,1523,6091,6737},{47,53,127,211,281,421,1123,1523,6091,8191},{47,53,127,211,281,421,1123,1523,6143,8191},{47,53,127,211,281,421,1123,1523,6737,8191},{47,53,127,211,281,421,1123,1523,5051,6091,8191},{47,53,127,211,281,421,1123,1523,6091,6143,8191},{47,53,127,211,281,421,1123,1523,6091,6737,8191}] (by decide +kernel) ⟨hc4119,hc4120,hc4121,hc4122,hc4123,hc4124,hc4125,hc4126,hc4127,hc4128,hc4129,hc4130,hc4131,hc4132,hc4133,hc4134,True.intro⟩

theorem hc4136 : searchClosed 50 11 {47,53,127,211,281,421,1123,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,421,1123,1523}) [{47,53,127,211,281,421,1123,1523}] (by decide +kernel) ⟨hc4135,True.intro⟩

theorem hc4137 : searchClosed 51 10 {47,53,127,211,281,421}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,281,421}) [{47,53,127,211,281,421},{47,53,127,211,281,421,1123},{47,53,127,211,281,421,1151},{47,53,127,211,281,421,1523},{47,53,127,211,281,421,1123,1151},{47,53,127,211,281,421,1123,1523}] (by decide +kernel) ⟨hc4083,hc4101,hc4102,hc4117,hc4118,hc4136,True.intro⟩

theorem hc4138 : searchClosed 49 12 {47,53,127,211,281,421,761}=true := by decide +kernel

theorem hc4139 : searchClosed 49 12 {47,53,127,211,281,421,761,3371}=true := by decide +kernel

theorem hc4140 : searchClosed 50 11 {47,53,127,211,281,421,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,421,761}) [{47,53,127,211,281,421,761},{47,53,127,211,281,421,761,3371}] (by decide +kernel) ⟨hc4138,hc4139,True.intro⟩

theorem hc4141 : searchClosed 48 13 {47,53,127,211,281,421,761,1123}=true := by decide +kernel

theorem hc4142 : searchClosed 48 13 {47,53,127,211,281,421,761,1123,5051}=true := by decide +kernel

theorem hc4143 : searchClosed 48 13 {47,53,127,211,281,421,761,1123,6143}=true := by decide +kernel

theorem hc4144 : searchClosed 48 13 {47,53,127,211,281,421,761,1123,6737}=true := by decide +kernel

theorem hc4145 : searchClosed 48 13 {47,53,127,211,281,421,761,1123,8191}=true := by decide +kernel

theorem hc4146 : searchClosed 48 13 {47,53,127,211,281,421,761,1123,5051,8191}=true := by decide +kernel

theorem hc4147 : searchClosed 48 13 {47,53,127,211,281,421,761,1123,6143,8191}=true := by decide +kernel

theorem hc4148 : searchClosed 48 13 {47,53,127,211,281,421,761,1123,6737,8191}=true := by decide +kernel

theorem hc4149 : searchClosed 49 12 {47,53,127,211,281,421,761,1123}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,281,421,761,1123}) [{47,53,127,211,281,421,761,1123},{47,53,127,211,281,421,761,1123,5051},{47,53,127,211,281,421,761,1123,6143},{47,53,127,211,281,421,761,1123,6737},{47,53,127,211,281,421,761,1123,8191},{47,53,127,211,281,421,761,1123,5051,8191},{47,53,127,211,281,421,761,1123,6143,8191},{47,53,127,211,281,421,761,1123,6737,8191}] (by decide +kernel) ⟨hc4141,hc4142,hc4143,hc4144,hc4145,hc4146,hc4147,hc4148,True.intro⟩

theorem hc4150 : searchClosed 50 11 {47,53,127,211,281,421,761,1123}=true := close_split (k:=49) (L:=11) (P:={47,53,127,211,281,421,761,1123}) [{47,53,127,211,281,421,761,1123}] (by decide +kernel) ⟨hc4149,True.intro⟩

theorem hc4151 : searchClosed 51 10 {47,53,127,211,281,421,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,211,281,421,761}) [{47,53,127,211,281,421,761},{47,53,127,211,281,421,761,1123}] (by decide +kernel) ⟨hc4140,hc4150,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
