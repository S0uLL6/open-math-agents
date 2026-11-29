import SeedBudget.SevenTableParts.Part0121

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2160 : searchClosed 50 11 {47,53,71,211,283,563}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283,563}) [{47,53,71,211,283,563},{47,53,71,211,283,563,2251}] (by decide +kernel) ⟨hc2156,hc2159,True.intro⟩

theorem hc2161 : searchClosed 51 10 {47,53,71,211,283,563}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,283,563}) [{47,53,71,211,283,563}] (by decide +kernel) ⟨hc2160,True.intro⟩

theorem hc2162 : searchClosed 48 13 {47,53,71,211,283,751}=true := by decide +kernel

theorem hc2163 : searchClosed 48 13 {47,53,71,211,283,751,6007}=true := by decide +kernel

theorem hc2164 : searchClosed 48 13 {47,53,71,211,283,751,6143}=true := by decide +kernel

theorem hc2165 : searchClosed 48 13 {47,53,71,211,283,751,6791}=true := by decide +kernel

theorem hc2166 : searchClosed 48 13 {47,53,71,211,283,751,8191}=true := by decide +kernel

theorem hc2167 : searchClosed 48 13 {47,53,71,211,283,751,6007,6143}=true := by decide +kernel

theorem hc2168 : searchClosed 48 13 {47,53,71,211,283,751,6007,6791}=true := by decide +kernel

theorem hc2169 : searchClosed 48 13 {47,53,71,211,283,751,6007,8191}=true := by decide +kernel

theorem hc2170 : searchClosed 48 13 {47,53,71,211,283,751,6143,8191}=true := by decide +kernel

theorem hc2171 : searchClosed 48 13 {47,53,71,211,283,751,6791,8191}=true := by decide +kernel

theorem hc2172 : searchClosed 48 13 {47,53,71,211,283,751,6007,6143,8191}=true := by decide +kernel

theorem hc2173 : searchClosed 48 13 {47,53,71,211,283,751,6007,6791,8191}=true := by decide +kernel

theorem hc2174 : searchClosed 49 12 {47,53,71,211,283,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,751}) [{47,53,71,211,283,751},{47,53,71,211,283,751,6007},{47,53,71,211,283,751,6143},{47,53,71,211,283,751,6791},{47,53,71,211,283,751,8191},{47,53,71,211,283,751,6007,6143},{47,53,71,211,283,751,6007,6791},{47,53,71,211,283,751,6007,8191},{47,53,71,211,283,751,6143,8191},{47,53,71,211,283,751,6791,8191},{47,53,71,211,283,751,6007,6143,8191},{47,53,71,211,283,751,6007,6791,8191}] (by decide +kernel) ⟨hc2162,hc2163,hc2164,hc2165,hc2166,hc2167,hc2168,hc2169,hc2170,hc2171,hc2172,hc2173,True.intro⟩

theorem hc2175 : searchClosed 48 13 {47,53,71,211,283,751,2531}=true := by decide +kernel

theorem hc2176 : searchClosed 48 13 {47,53,71,211,283,751,2531,6007}=true := by decide +kernel

theorem hc2177 : searchClosed 48 13 {47,53,71,211,283,751,2531,8191}=true := by decide +kernel

theorem hc2178 : searchClosed 48 13 {47,53,71,211,283,751,2531,6007,8191}=true := by decide +kernel

theorem hc2179 : searchClosed 49 12 {47,53,71,211,283,751,2531}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,751,2531}) [{47,53,71,211,283,751,2531},{47,53,71,211,283,751,2531,6007},{47,53,71,211,283,751,2531,8191},{47,53,71,211,283,751,2531,6007,8191}] (by decide +kernel) ⟨hc2175,hc2176,hc2177,hc2178,True.intro⟩

theorem hc2180 : searchClosed 50 11 {47,53,71,211,283,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283,751}) [{47,53,71,211,283,751},{47,53,71,211,283,751,2531}] (by decide +kernel) ⟨hc2174,hc2179,True.intro⟩

theorem hc2181 : searchClosed 48 13 {47,53,71,211,283,751,1697}=true := by decide +kernel

theorem hc2182 : searchClosed 48 13 {47,53,71,211,283,751,1697,6007}=true := by decide +kernel

theorem hc2183 : searchClosed 48 13 {47,53,71,211,283,751,1697,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
