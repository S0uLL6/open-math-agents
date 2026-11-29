import SeedBudget.SevenTableParts.Part0487

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5556 : searchClosed 49 12 {47,53,127,191,211,281,421,761}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,421,761}) [{47,53,127,191,211,281,421,761},{47,53,127,191,211,281,421,761,8191}] (by decide +kernel) ⟨hc5552,hc5555,True.intro⟩

theorem hc5557 : searchClosed 50 11 {47,53,127,191,211,281,421,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,421,761}) [{47,53,127,191,211,281,421,761}] (by decide +kernel) ⟨hc5556,True.intro⟩

theorem hc5558 : searchClosed 32 29 {47,53,127,191,211,281,421,761,1123}=true := by decide +kernel

theorem hc5559 : searchClosed 32 29 {47,53,127,191,211,281,421,761,1123,297678847}=true := by decide +kernel

theorem hc5560 : searchClosed 32 29 {47,53,127,191,211,281,421,761,1123,328070143}=true := by decide +kernel

theorem hc5561 : searchClosed 32 29 {47,53,127,191,211,281,421,761,1123,489542167}=true := by decide +kernel

theorem hc5562 : searchClosed 33 28 {47,53,127,191,211,281,421,761,1123}=true := close_split (k:=32) (L:=28) (P:={47,53,127,191,211,281,421,761,1123}) [{47,53,127,191,211,281,421,761,1123},{47,53,127,191,211,281,421,761,1123,297678847},{47,53,127,191,211,281,421,761,1123,328070143},{47,53,127,191,211,281,421,761,1123,489542167}] (by decide +kernel) ⟨hc5558,hc5559,hc5560,hc5561,True.intro⟩

theorem hc5563 : searchClosed 33 28 {47,53,127,191,211,281,421,761,1123,219640831}=true := by decide +kernel

theorem hc5564 : searchClosed 33 28 {47,53,127,191,211,281,421,761,1123,220725247}=true := by decide +kernel

theorem hc5565 : searchClosed 33 28 {47,53,127,191,211,281,421,761,1123,219640831,220725247}=true := by decide +kernel

theorem hc5566 : searchClosed 34 27 {47,53,127,191,211,281,421,761,1123}=true := close_split (k:=33) (L:=27) (P:={47,53,127,191,211,281,421,761,1123}) [{47,53,127,191,211,281,421,761,1123},{47,53,127,191,211,281,421,761,1123,219640831},{47,53,127,191,211,281,421,761,1123,220725247},{47,53,127,191,211,281,421,761,1123,219640831,220725247}] (by decide +kernel) ⟨hc5562,hc5563,hc5564,hc5565,True.intro⟩

theorem hc5567 : searchClosed 32 29 {47,53,127,191,211,281,421,761,1123,74419711}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
