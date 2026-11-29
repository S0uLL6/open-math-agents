import SeedBudget.SevenTableParts.Part0127

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2280 : searchClosed 44 17 {47,53,71,211,281,283}=true := by decide +kernel

theorem hc2281 : searchClosed 44 17 {47,53,71,211,281,283,131071}=true := by decide +kernel

theorem hc2282 : searchClosed 45 16 {47,53,71,211,281,283}=true := close_split (k:=44) (L:=16) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283},{47,53,71,211,281,283,131071}] (by decide +kernel) ⟨hc2280,hc2281,True.intro⟩

theorem hc2283 : searchClosed 46 15 {47,53,71,211,281,283}=true := close_split (k:=45) (L:=15) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283}] (by decide +kernel) ⟨hc2282,True.intro⟩

theorem hc2284 : searchClosed 47 14 {47,53,71,211,281,283}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283}] (by decide +kernel) ⟨hc2283,True.intro⟩

theorem hc2285 : searchClosed 48 13 {47,53,71,211,281,283}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,281,283}) [{47,53,71,211,281,283}] (by decide +kernel) ⟨hc2284,True.intro⟩

theorem hc2286 : searchClosed 40 21 {47,53,71,211,281,283,8191}=true := by decide +kernel

theorem hc2287 : searchClosed 40 21 {47,53,71,211,281,283,8191,1272367}=true := by decide +kernel

theorem hc2288 : searchClosed 40 21 {47,53,71,211,281,283,8191,1728511}=true := by decide +kernel

theorem hc2289 : searchClosed 40 21 {47,53,71,211,281,283,8191,1272367,1728511}=true := by decide +kernel

theorem hc2290 : searchClosed 41 20 {47,53,71,211,281,283,8191}=true := close_split (k:=40) (L:=20) (P:={47,53,71,211,281,283,8191}) [{47,53,71,211,281,283,8191},{47,53,71,211,281,283,8191,1272367},{47,53,71,211,281,283,8191,1728511},{47,53,71,211,281,283,8191,1272367,1728511}] (by decide +kernel) ⟨hc2286,hc2287,hc2288,hc2289,True.intro⟩

theorem hc2291 : searchClosed 40 21 {47,53,71,211,281,283,8191,579583}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
