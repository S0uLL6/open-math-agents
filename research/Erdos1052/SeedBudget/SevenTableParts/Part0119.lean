import SeedBudget.SevenTableParts.Part0118

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2088 : searchClosed 47 14 {47,53,71,191,283,751,6007,8191,13567}=true := by decide +kernel

theorem hc2089 : searchClosed 47 14 {47,53,71,191,283,751,6007,8191,16381}=true := by decide +kernel

theorem hc2090 : searchClosed 47 14 {47,53,71,191,283,751,6007,8191,13567,16381}=true := by decide +kernel

theorem hc2091 : searchClosed 48 13 {47,53,71,191,283,751,6007,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,191,283,751,6007,8191}) [{47,53,71,191,283,751,6007,8191},{47,53,71,191,283,751,6007,8191,13567},{47,53,71,191,283,751,6007,8191,16381},{47,53,71,191,283,751,6007,8191,13567,16381}] (by decide +kernel) ⟨hc2087,hc2088,hc2089,hc2090,True.intro⟩

theorem hc2092 : searchClosed 49 12 {47,53,71,191,283,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,283,751}) [{47,53,71,191,283,751},{47,53,71,191,283,751,6007},{47,53,71,191,283,751,8191},{47,53,71,191,283,751,6007,8191}] (by decide +kernel) ⟨hc2080,hc2081,hc2086,hc2091,True.intro⟩

theorem hc2093 : searchClosed 48 13 {47,53,71,191,283,751,3391}=true := by decide +kernel

theorem hc2094 : searchClosed 48 13 {47,53,71,191,283,751,3391,6007}=true := by decide +kernel

theorem hc2095 : searchClosed 48 13 {47,53,71,191,283,751,3391,6781}=true := by decide +kernel

theorem hc2096 : searchClosed 48 13 {47,53,71,191,283,751,3391,8191}=true := by decide +kernel

theorem hc2097 : searchClosed 48 13 {47,53,71,191,283,751,3391,6007,6781}=true := by decide +kernel

theorem hc2098 : searchClosed 48 13 {47,53,71,191,283,751,3391,6007,8191}=true := by decide +kernel

theorem hc2099 : searchClosed 48 13 {47,53,71,191,283,751,3391,6781,8191}=true := by decide +kernel

theorem hc2100 : searchClosed 48 13 {47,53,71,191,283,751,3391,6007,6781,8191}=true := by decide +kernel

theorem hc2101 : searchClosed 49 12 {47,53,71,191,283,751,3391}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,283,751,3391}) [{47,53,71,191,283,751,3391},{47,53,71,191,283,751,3391,6007},{47,53,71,191,283,751,3391,6781},{47,53,71,191,283,751,3391,8191},{47,53,71,191,283,751,3391,6007,6781},{47,53,71,191,283,751,3391,6007,8191},{47,53,71,191,283,751,3391,6781,8191},{47,53,71,191,283,751,3391,6007,6781,8191}] (by decide +kernel) ⟨hc2093,hc2094,hc2095,hc2096,hc2097,hc2098,hc2099,hc2100,True.intro⟩

theorem hc2102 : searchClosed 50 11 {47,53,71,191,283,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,191,283,751}) [{47,53,71,191,283,751},{47,53,71,191,283,751,3391}] (by decide +kernel) ⟨hc2092,hc2101,True.intro⟩

theorem hc2103 : searchClosed 51 10 {47,53,71,191,283,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,191,283,751}) [{47,53,71,191,283,751}] (by decide +kernel) ⟨hc2102,True.intro⟩

theorem hc2104 : searchClosed 52 9 {47,53,71,191,283}=true := close_split (k:=51) (L:=9) (P:={47,53,71,191,283}) [{47,53,71,191,283},{47,53,71,191,283,751}] (by decide +kernel) ⟨hc2079,hc2103,True.intro⟩

theorem hc2105 : searchClosed 53 8 {47,53,71,191}=true := close_split (k:=52) (L:=8) (P:={47,53,71,191}) [{47,53,71,191},{47,53,71,191,283}] (by decide +kernel) ⟨hc2069,hc2104,True.intro⟩

theorem hc2106 : searchClosed 48 13 {47,53,71,211}=true := by decide +kernel

theorem hc2107 : searchClosed 48 13 {47,53,71,211,6143}=true := by decide +kernel

theorem hc2108 : searchClosed 48 13 {47,53,71,211,6673}=true := by decide +kernel

theorem hc2109 : searchClosed 48 13 {47,53,71,211,8191}=true := by decide +kernel

theorem hc2110 : searchClosed 48 13 {47,53,71,211,6143,6673}=true := by decide +kernel

theorem hc2111 : searchClosed 48 13 {47,53,71,211,6143,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
