import SeedBudget.SevenTableParts.Part0429

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4932 : searchClosed 48 13 {47,53,127,191,211,281,1523,8191}=true := by decide +kernel

theorem hc4933 : searchClosed 48 13 {47,53,127,191,211,281,1523,6091,8191}=true := by decide +kernel

theorem hc4934 : searchClosed 49 12 {47,53,127,191,211,281,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,1523}) [{47,53,127,191,211,281,1523},{47,53,127,191,211,281,1523,6091},{47,53,127,191,211,281,1523,8191},{47,53,127,191,211,281,1523,6091,8191}] (by decide +kernel) ⟨hc4930,hc4931,hc4932,hc4933,True.intro⟩

theorem hc4935 : searchClosed 50 11 {47,53,127,191,211,281,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,1523}) [{47,53,127,191,211,281,1523}] (by decide +kernel) ⟨hc4934,True.intro⟩

theorem hc4936 : searchClosed 48 13 {47,53,127,191,211,281,1123,1523}=true := by decide +kernel

theorem hc4937 : searchClosed 48 13 {47,53,127,191,211,281,1123,1523,6091}=true := by decide +kernel

theorem hc4938 : searchClosed 48 13 {47,53,127,191,211,281,1123,1523,8191}=true := by decide +kernel

theorem hc4939 : searchClosed 48 13 {47,53,127,191,211,281,1123,1523,6091,8191}=true := by decide +kernel

theorem hc4940 : searchClosed 49 12 {47,53,127,191,211,281,1123,1523}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,281,1123,1523}) [{47,53,127,191,211,281,1123,1523},{47,53,127,191,211,281,1123,1523,6091},{47,53,127,191,211,281,1123,1523,8191},{47,53,127,191,211,281,1123,1523,6091,8191}] (by decide +kernel) ⟨hc4936,hc4937,hc4938,hc4939,True.intro⟩

theorem hc4941 : searchClosed 50 11 {47,53,127,191,211,281,1123,1523}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,281,1123,1523}) [{47,53,127,191,211,281,1123,1523}] (by decide +kernel) ⟨hc4940,True.intro⟩

theorem hc4942 : searchClosed 51 10 {47,53,127,191,211,281}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,281}) [{47,53,127,191,211,281},{47,53,127,191,211,281,1123},{47,53,127,191,211,281,1523},{47,53,127,191,211,281,1123,1523}] (by decide +kernel) ⟨hc4918,hc4929,hc4935,hc4941,True.intro⟩

theorem hc4943 : searchClosed 50 11 {47,53,127,191,211,281,761}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
