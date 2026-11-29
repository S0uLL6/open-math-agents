import SeedBudget.SevenTableParts.Part0485

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5532 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,1523,6091}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,421,1123,1523,6091}) [{47,53,127,191,211,281,421,1123,1523,6091}] (by decide +kernel) ⟨hc5531,True.intro⟩

theorem hc5533 : searchClosed 46 15 {47,53,127,191,211,281,421,1123,1523,8191}=true := by decide +kernel

theorem hc5534 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,1523,8191}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,281,421,1123,1523,8191}) [{47,53,127,191,211,281,421,1123,1523,8191}] (by decide +kernel) ⟨hc5533,True.intro⟩

theorem hc5535 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,8191,16381}=true := by decide +kernel

theorem hc5536 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,8191,16381,53887}=true := by decide +kernel

theorem hc5537 : searchClosed 46 15 {47,53,127,191,211,281,421,1123,1523,8191,16381}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,281,421,1123,1523,8191,16381}) [{47,53,127,191,211,281,421,1123,1523,8191,16381},{47,53,127,191,211,281,421,1123,1523,8191,16381,53887}] (by decide +kernel) ⟨hc5535,hc5536,True.intro⟩

theorem hc5538 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,1523,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,281,421,1123,1523,8191,16381}) [{47,53,127,191,211,281,421,1123,1523,8191,16381}] (by decide +kernel) ⟨hc5537,True.intro⟩

theorem hc5539 : searchClosed 48 13 {47,53,127,191,211,281,421,1123,1523,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,281,421,1123,1523,8191}) [{47,53,127,191,211,281,421,1123,1523,8191},{47,53,127,191,211,281,421,1123,1523,8191,16381}] (by decide +kernel) ⟨hc5534,hc5538,True.intro⟩

theorem hc5540 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,6091,8191}=true := by decide +kernel

theorem hc5541 : searchClosed 45 16 {47,53,127,191,211,281,421,1123,1523,6091,8191,53887}=true := by decide +kernel

theorem hc5542 : searchClosed 46 15 {47,53,127,191,211,281,421,1123,1523,6091,8191}=true := close_split (k:=45) (L:=15) (P:={47,53,127,191,211,281,421,1123,1523,6091,8191}) [{47,53,127,191,211,281,421,1123,1523,6091,8191},{47,53,127,191,211,281,421,1123,1523,6091,8191,53887}] (by decide +kernel) ⟨hc5540,hc5541,True.intro⟩

theorem hc5543 : searchClosed 47 14 {47,53,127,191,211,281,421,1123,1523,6091,8191}=true := close_split (k:=46) (L:=14) (P:={47,53,127,191,211,281,421,1123,1523,6091,8191}) [{47,53,127,191,211,281,421,1123,1523,6091,8191}] (by decide +kernel) ⟨hc5542,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
