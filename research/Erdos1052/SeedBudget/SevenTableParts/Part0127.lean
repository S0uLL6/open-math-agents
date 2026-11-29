import SeedBudget.SevenTableParts.Part0126

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2256 : searchClosed 49 12 {47,53,71,211,421,563,2251}=true := by decide +kernel

theorem hc2257 : searchClosed 50 11 {47,53,71,211,421,563}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,421,563}) [{47,53,71,211,421,563},{47,53,71,211,421,563,2251}] (by decide +kernel) ⟨hc2255,hc2256,True.intro⟩

theorem hc2258 : searchClosed 51 10 {47,53,71,211,421,563}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,421,563}) [{47,53,71,211,421,563}] (by decide +kernel) ⟨hc2257,True.intro⟩

theorem hc2259 : searchClosed 48 13 {47,53,71,211,421,751}=true := by decide +kernel

theorem hc2260 : searchClosed 48 13 {47,53,71,211,421,751,5051}=true := by decide +kernel

theorem hc2261 : searchClosed 48 13 {47,53,71,211,421,751,6007}=true := by decide +kernel

theorem hc2262 : searchClosed 48 13 {47,53,71,211,421,751,6143}=true := by decide +kernel

theorem hc2263 : searchClosed 48 13 {47,53,71,211,421,751,8191}=true := by decide +kernel

theorem hc2264 : searchClosed 48 13 {47,53,71,211,421,751,5051,6007}=true := by decide +kernel

theorem hc2265 : searchClosed 48 13 {47,53,71,211,421,751,5051,8191}=true := by decide +kernel

theorem hc2266 : searchClosed 48 13 {47,53,71,211,421,751,6007,6143}=true := by decide +kernel

theorem hc2267 : searchClosed 48 13 {47,53,71,211,421,751,6007,8191}=true := by decide +kernel

theorem hc2268 : searchClosed 48 13 {47,53,71,211,421,751,6143,8191}=true := by decide +kernel

theorem hc2269 : searchClosed 48 13 {47,53,71,211,421,751,5051,6007,8191}=true := by decide +kernel

theorem hc2270 : searchClosed 48 13 {47,53,71,211,421,751,6007,6143,8191}=true := by decide +kernel

theorem hc2271 : searchClosed 49 12 {47,53,71,211,421,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,421,751}) [{47,53,71,211,421,751},{47,53,71,211,421,751,5051},{47,53,71,211,421,751,6007},{47,53,71,211,421,751,6143},{47,53,71,211,421,751,8191},{47,53,71,211,421,751,5051,6007},{47,53,71,211,421,751,5051,8191},{47,53,71,211,421,751,6007,6143},{47,53,71,211,421,751,6007,8191},{47,53,71,211,421,751,6143,8191},{47,53,71,211,421,751,5051,6007,8191},{47,53,71,211,421,751,6007,6143,8191}] (by decide +kernel) ⟨hc2259,hc2260,hc2261,hc2262,hc2263,hc2264,hc2265,hc2266,hc2267,hc2268,hc2269,hc2270,True.intro⟩

theorem hc2272 : searchClosed 48 13 {47,53,71,211,421,751,3407}=true := by decide +kernel

theorem hc2273 : searchClosed 48 13 {47,53,71,211,421,751,3407,6007}=true := by decide +kernel

theorem hc2274 : searchClosed 48 13 {47,53,71,211,421,751,3407,8191}=true := by decide +kernel

theorem hc2275 : searchClosed 48 13 {47,53,71,211,421,751,3407,6007,8191}=true := by decide +kernel

theorem hc2276 : searchClosed 49 12 {47,53,71,211,421,751,3407}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,421,751,3407}) [{47,53,71,211,421,751,3407},{47,53,71,211,421,751,3407,6007},{47,53,71,211,421,751,3407,8191},{47,53,71,211,421,751,3407,6007,8191}] (by decide +kernel) ⟨hc2272,hc2273,hc2274,hc2275,True.intro⟩

theorem hc2277 : searchClosed 50 11 {47,53,71,211,421,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,421,751}) [{47,53,71,211,421,751},{47,53,71,211,421,751,3407}] (by decide +kernel) ⟨hc2271,hc2276,True.intro⟩

theorem hc2278 : searchClosed 51 10 {47,53,71,211,421,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,421,751}) [{47,53,71,211,421,751}] (by decide +kernel) ⟨hc2277,True.intro⟩

theorem hc2279 : searchClosed 52 9 {47,53,71,211,421}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,421}) [{47,53,71,211,421},{47,53,71,211,421,563},{47,53,71,211,421,751}] (by decide +kernel) ⟨hc2252,hc2258,hc2278,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
