import SeedBudget.SevenTableParts.Part0120

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2136 : searchClosed 50 11 {47,53,71,211,281,1123}=true := by decide +kernel

theorem hc2137 : searchClosed 51 10 {47,53,71,211,281}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,281}) [{47,53,71,211,281},{47,53,71,211,281,1123}] (by decide +kernel) ⟨hc2135,hc2136,True.intro⟩

theorem hc2138 : searchClosed 52 9 {47,53,71,211,281}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,281}) [{47,53,71,211,281}] (by decide +kernel) ⟨hc2137,True.intro⟩

theorem hc2139 : searchClosed 48 13 {47,53,71,211,283}=true := by decide +kernel

theorem hc2140 : searchClosed 48 13 {47,53,71,211,283,6143}=true := by decide +kernel

theorem hc2141 : searchClosed 48 13 {47,53,71,211,283,6791}=true := by decide +kernel

theorem hc2142 : searchClosed 48 13 {47,53,71,211,283,8191}=true := by decide +kernel

theorem hc2143 : searchClosed 48 13 {47,53,71,211,283,6143,8191}=true := by decide +kernel

theorem hc2144 : searchClosed 48 13 {47,53,71,211,283,6791,8191}=true := by decide +kernel

theorem hc2145 : searchClosed 49 12 {47,53,71,211,283}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283}) [{47,53,71,211,283},{47,53,71,211,283,6143},{47,53,71,211,283,6791},{47,53,71,211,283,8191},{47,53,71,211,283,6143,8191},{47,53,71,211,283,6791,8191}] (by decide +kernel) ⟨hc2139,hc2140,hc2141,hc2142,hc2143,hc2144,True.intro⟩

theorem hc2146 : searchClosed 49 12 {47,53,71,211,283,2531}=true := by decide +kernel

theorem hc2147 : searchClosed 50 11 {47,53,71,211,283}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283}) [{47,53,71,211,283},{47,53,71,211,283,2531}] (by decide +kernel) ⟨hc2145,hc2146,True.intro⟩

theorem hc2148 : searchClosed 50 11 {47,53,71,211,283,1697}=true := by decide +kernel

theorem hc2149 : searchClosed 51 10 {47,53,71,211,283}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,283}) [{47,53,71,211,283},{47,53,71,211,283,1697}] (by decide +kernel) ⟨hc2147,hc2148,True.intro⟩

theorem hc2150 : searchClosed 48 13 {47,53,71,211,283,563}=true := by decide +kernel

theorem hc2151 : searchClosed 47 14 {47,53,71,211,283,563,8191}=true := by decide +kernel

theorem hc2152 : searchClosed 47 14 {47,53,71,211,283,563,8191,9007}=true := by decide +kernel

theorem hc2153 : searchClosed 47 14 {47,53,71,211,283,563,8191,16381}=true := by decide +kernel

theorem hc2154 : searchClosed 47 14 {47,53,71,211,283,563,8191,9007,16381}=true := by decide +kernel

theorem hc2155 : searchClosed 48 13 {47,53,71,211,283,563,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,283,563,8191}) [{47,53,71,211,283,563,8191},{47,53,71,211,283,563,8191,9007},{47,53,71,211,283,563,8191,16381},{47,53,71,211,283,563,8191,9007,16381}] (by decide +kernel) ⟨hc2151,hc2152,hc2153,hc2154,True.intro⟩

theorem hc2156 : searchClosed 49 12 {47,53,71,211,283,563}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,563}) [{47,53,71,211,283,563},{47,53,71,211,283,563,8191}] (by decide +kernel) ⟨hc2150,hc2155,True.intro⟩

theorem hc2157 : searchClosed 48 13 {47,53,71,211,283,563,2251}=true := by decide +kernel

theorem hc2158 : searchClosed 48 13 {47,53,71,211,283,563,2251,8191}=true := by decide +kernel

theorem hc2159 : searchClosed 49 12 {47,53,71,211,283,563,2251}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,563,2251}) [{47,53,71,211,283,563,2251},{47,53,71,211,283,563,2251,8191}] (by decide +kernel) ⟨hc2157,hc2158,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
