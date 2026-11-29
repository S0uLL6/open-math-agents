import SeedBudget.SevenTableParts.Part0117

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2064 : searchClosed 48 13 {47,53,71,191,751,3391,6781,8191}=true := by decide +kernel

theorem hc2065 : searchClosed 48 13 {47,53,71,191,751,3391,6007,6781,8191}=true := by decide +kernel

theorem hc2066 : searchClosed 49 12 {47,53,71,191,751,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,751,3391}) [{47,53,71,191,751,3391},{47,53,71,191,751,3391,6007},{47,53,71,191,751,3391,6781},{47,53,71,191,751,3391,8191},{47,53,71,191,751,3391,6007,6781},{47,53,71,191,751,3391,6007,8191},{47,53,71,191,751,3391,6781,8191},{47,53,71,191,751,3391,6007,6781,8191}] (by decide +kernel) ⟨hc2058,hc2059,hc2060,hc2061,hc2062,hc2063,hc2064,hc2065,True.intro⟩

theorem hc2067 : searchClosed 50 11 {47,53,71,191,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,191,751}) [{47,53,71,191,751},{47,53,71,191,751,3391}] (by decide +kernel) ⟨hc2057,hc2066,True.intro⟩

theorem hc2068 : searchClosed 51 10 {47,53,71,191,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,191,751}) [{47,53,71,191,751}] (by decide +kernel) ⟨hc2067,True.intro⟩

theorem hc2069 : searchClosed 52 9 {47,53,71,191}=true := close_split (k:=51) (L:=9) (P:={47,53,71,191}) [{47,53,71,191},{47,53,71,191,751}] (by decide +kernel) ⟨hc2056,hc2068,True.intro⟩

theorem hc2070 : searchClosed 48 13 {47,53,71,191,283}=true := by decide +kernel

theorem hc2071 : searchClosed 48 13 {47,53,71,191,283,8191}=true := by decide +kernel

theorem hc2072 : searchClosed 49 12 {47,53,71,191,283}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,283}) [{47,53,71,191,283},{47,53,71,191,283,8191}] (by decide +kernel) ⟨hc2070,hc2071,True.intro⟩

theorem hc2073 : searchClosed 48 13 {47,53,71,191,283,3391}=true := by decide +kernel

theorem hc2074 : searchClosed 48 13 {47,53,71,191,283,3391,6781}=true := by decide +kernel

theorem hc2075 : searchClosed 48 13 {47,53,71,191,283,3391,8191}=true := by decide +kernel

theorem hc2076 : searchClosed 48 13 {47,53,71,191,283,3391,6781,8191}=true := by decide +kernel

theorem hc2077 : searchClosed 49 12 {47,53,71,191,283,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,283,3391}) [{47,53,71,191,283,3391},{47,53,71,191,283,3391,6781},{47,53,71,191,283,3391,8191},{47,53,71,191,283,3391,6781,8191}] (by decide +kernel) ⟨hc2073,hc2074,hc2075,hc2076,True.intro⟩

theorem hc2078 : searchClosed 50 11 {47,53,71,191,283}=true := close_split (k:=49) (L:=11) (P:={47,53,71,191,283}) [{47,53,71,191,283},{47,53,71,191,283,3391}] (by decide +kernel) ⟨hc2072,hc2077,True.intro⟩

theorem hc2079 : searchClosed 51 10 {47,53,71,191,283}=true := close_split (k:=50) (L:=10) (P:={47,53,71,191,283}) [{47,53,71,191,283}] (by decide +kernel) ⟨hc2078,True.intro⟩

theorem hc2080 : searchClosed 48 13 {47,53,71,191,283,751}=true := by decide +kernel

theorem hc2081 : searchClosed 48 13 {47,53,71,191,283,751,6007}=true := by decide +kernel

theorem hc2082 : searchClosed 47 14 {47,53,71,191,283,751,8191}=true := by decide +kernel

theorem hc2083 : searchClosed 47 14 {47,53,71,191,283,751,8191,13567}=true := by decide +kernel

theorem hc2084 : searchClosed 47 14 {47,53,71,191,283,751,8191,16381}=true := by decide +kernel

theorem hc2085 : searchClosed 47 14 {47,53,71,191,283,751,8191,13567,16381}=true := by decide +kernel

theorem hc2086 : searchClosed 48 13 {47,53,71,191,283,751,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,191,283,751,8191}) [{47,53,71,191,283,751,8191},{47,53,71,191,283,751,8191,13567},{47,53,71,191,283,751,8191,16381},{47,53,71,191,283,751,8191,13567,16381}] (by decide +kernel) ⟨hc2082,hc2083,hc2084,hc2085,True.intro⟩

theorem hc2087 : searchClosed 47 14 {47,53,71,191,283,751,6007,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
