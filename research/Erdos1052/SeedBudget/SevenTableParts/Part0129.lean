import SeedBudget.SevenTableParts.Part0128

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2292 : searchClosed 40 21 {47,53,71,211,281,283,8191,579583,1728511}=true := by decide +kernel

theorem hc2293 : searchClosed 41 20 {47,53,71,211,281,283,8191,579583}=true := close_split (k:=40) (L:=20) (P:={47,53,71,211,281,283,8191,579583}) [{47,53,71,211,281,283,8191,579583},{47,53,71,211,281,283,8191,579583,1728511}] (by decide +kernel) ⟨hc2291,hc2292,True.intro⟩

theorem hc2294 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447}=true := by decide +kernel

theorem hc2295 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447,1272367}=true := by decide +kernel

theorem hc2296 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447,1728511}=true := by decide +kernel

theorem hc2297 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447,2096893}=true := by decide +kernel

theorem hc2298 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447,1272367,1728511}=true := by decide +kernel

theorem hc2299 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447,1272367,2096893}=true := by decide +kernel

theorem hc2300 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447,1728511,2096893}=true := by decide +kernel

theorem hc2301 : searchClosed 39 22 {47,53,71,211,281,283,8191,1048447,1272367,1728511,2096893}=true := by decide +kernel

theorem hc2302 : searchClosed 39 22 {47,53,71,211,281,283,8191,1048447,1272367,1728511,2096893,2544733}=true := by decide +kernel

theorem hc2303 : searchClosed 40 21 {47,53,71,211,281,283,8191,1048447,1272367,1728511,2096893}=true := close_split (k:=39) (L:=21) (P:={47,53,71,211,281,283,8191,1048447,1272367,1728511,2096893}) [{47,53,71,211,281,283,8191,1048447,1272367,1728511,2096893},{47,53,71,211,281,283,8191,1048447,1272367,1728511,2096893,2544733}] (by decide +kernel) ⟨hc2301,hc2302,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
