import SeedBudget.SevenTableParts.Part0114

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2016 : searchClosed 48 13 {47,53,71,283,383,751,1531,3391,6007}=true := by decide +kernel

theorem hc2017 : searchClosed 48 13 {47,53,71,283,383,751,1531,3391,6781}=true := by decide +kernel

theorem hc2018 : searchClosed 48 13 {47,53,71,283,383,751,1531,3391,8191}=true := by decide +kernel

theorem hc2019 : searchClosed 48 13 {47,53,71,283,383,751,1531,3391,6007,6781}=true := by decide +kernel

theorem hc2020 : searchClosed 48 13 {47,53,71,283,383,751,1531,3391,6007,8191}=true := by decide +kernel

theorem hc2021 : searchClosed 48 13 {47,53,71,283,383,751,1531,3391,6781,8191}=true := by decide +kernel

theorem hc2022 : searchClosed 48 13 {47,53,71,283,383,751,1531,3391,6007,6781,8191}=true := by decide +kernel

theorem hc2023 : searchClosed 49 12 {47,53,71,283,383,751,1531,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,283,383,751,1531,3391}) [{47,53,71,283,383,751,1531,3391},{47,53,71,283,383,751,1531,3391,6007},{47,53,71,283,383,751,1531,3391,6781},{47,53,71,283,383,751,1531,3391,8191},{47,53,71,283,383,751,1531,3391,6007,6781},{47,53,71,283,383,751,1531,3391,6007,8191},{47,53,71,283,383,751,1531,3391,6781,8191},{47,53,71,283,383,751,1531,3391,6007,6781,8191}] (by decide +kernel) ⟨hc2015,hc2016,hc2017,hc2018,hc2019,hc2020,hc2021,hc2022,True.intro⟩

theorem hc2024 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391}=true := by decide +kernel

theorem hc2025 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007}=true := by decide +kernel

theorem hc2026 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6121}=true := by decide +kernel

theorem hc2027 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6781}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
