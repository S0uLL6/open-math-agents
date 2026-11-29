import SeedBudget.SevenTableParts.Part0130

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2316 : searchClosed 39 22 {47,53,71,211,281,283,8191,524287,1272367,2544733}=true := by decide +kernel

theorem hc2317 : searchClosed 40 21 {47,53,71,211,281,283,8191,524287,1272367}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,281,283,8191,524287,1272367}) [{47,53,71,211,281,283,8191,524287,1272367},{47,53,71,211,281,283,8191,524287,1272367,2544733}] (by decide +kernel) ⟨hc2315,hc2316,True.intro⟩

theorem hc2318 : searchClosed 40 21 {47,53,71,211,281,283,8191,524287,1728511}=true := by decide +kernel

theorem hc2319 : searchClosed 39 22 {47,53,71,211,281,283,8191,524287,1272367,1728511}=true := by decide +kernel

theorem hc2320 : searchClosed 39 22 {47,53,71,211,281,283,8191,524287,1272367,1728511,2544733}=true := by decide +kernel

theorem hc2321 : searchClosed 40 21 {47,53,71,211,281,283,8191,524287,1272367,1728511}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,281,283,8191,524287,1272367,1728511}) [{47,53,71,211,281,283,8191,524287,1272367,1728511},{47,53,71,211,281,283,8191,524287,1272367,1728511,2544733}] (by decide +kernel) ⟨hc2319,hc2320,True.intro⟩

theorem hc2322 : searchClosed 41 20 {47,53,71,211,281,283,8191,524287}=true := close_split (k:=40) (L:=20) (P:={47,53,71,211,281,283,8191,524287}) [{47,53,71,211,281,283,8191,524287},{47,53,71,211,281,283,8191,524287,1272367},{47,53,71,211,281,283,8191,524287,1728511},{47,53,71,211,281,283,8191,524287,1272367,1728511}] (by decide +kernel) ⟨hc2314,hc2317,hc2318,hc2321,True.intro⟩

theorem hc2323 : searchClosed 38 23 {47,53,71,211,281,283,8191,524287,579583}=true := by decide +kernel

theorem hc2324 : searchClosed 38 23 {47,53,71,211,281,283,8191,524287,579583,4636663}=true := by decide +kernel

theorem hc2325 : searchClosed 39 22 {47,53,71,211,281,283,8191,524287,579583}=true := close_split (k:=38) (L:=22) (P:={47,53,71,211,281,283,8191,524287,579583}) [{47,53,71,211,281,283,8191,524287,579583},{47,53,71,211,281,283,8191,524287,579583,4636663}] (by decide +kernel) ⟨hc2323,hc2324,True.intro⟩

theorem hc2326 : searchClosed 40 21 {47,53,71,211,281,283,8191,524287,579583}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,281,283,8191,524287,579583}) [{47,53,71,211,281,283,8191,524287,579583}] (by decide +kernel) ⟨hc2325,True.intro⟩

theorem hc2327 : searchClosed 37 24 {47,53,71,211,281,283,8191,524287,579583,1728511}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
