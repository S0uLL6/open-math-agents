import SeedBudget.SevenTableParts.Part0486

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5544 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,6091,8191,16381}=true := by decide +kernel

theorem hc5545 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,6091,8191,16381,53887}=true := by decide +kernel

theorem hc5546 : searchClosed 46 15 {47,53,127,191,211,281,421,1123,1523,6091,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,281,421,1123,1523,6091,8191,16381}) [{47,53,127,191,211,281,421,1123,1523,6091,8191,16381},{47,53,127,191,211,281,421,1123,1523,6091,8191,16381,53887}] (by decide +kernel) ⟨hc5544,hc5545,True.intro⟩

theorem hc5547 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,1523,6091,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,281,421,1123,1523,6091,8191,16381}) [{47,53,127,191,211,281,421,1123,1523,6091,8191,16381}] (by decide +kernel) ⟨hc5546,True.intro⟩

theorem hc5548 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,1523,6091,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,421,1123,1523,6091,8191}) [{47,53,127,191,211,281,421,1123,1523,6091,8191},{47,53,127,191,211,281,421,1123,1523,6091,8191,16381}] (by decide +kernel) ⟨hc5543,hc5547,True.intro⟩

theorem hc5549 : searchClosed 49 12 {47,53,127,191,211,281,421,1123,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,421,1123,1523}) [{47,53,127,191,211,281,421,1123,1523},{47,53,127,191,211,281,421,1123,1523,6091},{47,53,127,191,211,281,421,1123,1523,8191},{47,53,127,191,211,281,421,1123,1523,6091,8191}] (by decide +kernel) ⟨hc5527,hc5532,hc5539,hc5548,True.intro⟩

theorem hc5550 : searchClosed 50 11 {47,53,127,191,211,281,421,1123,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,421,1123,1523}) [{47,53,127,191,211,281,421,1123,1523}] (by decide +kernel) ⟨hc5549,True.intro⟩

theorem hc5551 : searchClosed 51 10 {47,53,127,191,211,281,421}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,281,421}) [{47,53,127,191,211,281,421},{47,53,127,191,211,281,421,1123},{47,53,127,191,211,281,421,1523},{47,53,127,191,211,281,421,1123,1523}] (by decide +kernel) ⟨hc5496,hc5520,hc5526,hc5550,True.intro⟩

theorem hc5552 : searchClosed 48 13 {47,53,127,191,211,281,421,761}=true := by decide +kernel

theorem hc5553 : searchClosed 47 14 {47,53,127,191,211,281,421,761,8191}=true := by decide +kernel

theorem hc5554 : searchClosed 47 14 {47,53,127,191,211,281,421,761,8191,16381}=true := by decide +kernel

theorem hc5555 : searchClosed 48 13 {47,53,127,191,211,281,421,761,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,421,761,8191}) [{47,53,127,191,211,281,421,761,8191},{47,53,127,191,211,281,421,761,8191,16381}] (by decide +kernel) ⟨hc5553,hc5554,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
