import SeedBudget.SevenTableParts.Part0316

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3276 : searchClosed 47 14 {47,53,71,211,383,421,751,1531,8191,16381}=true := close_split (k:=46) (L:=14) (P:={47,53,71,211,383,421,751,1531,8191,16381}) [{47,53,71,211,383,421,751,1531,8191,16381}] (by decide +kernel) ⟨hc3275,True.intro⟩

theorem hc3277 : searchClosed 48 13 {47,53,71,211,383,421,751,1531,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,421,751,1531,8191}) [{47,53,71,211,383,421,751,1531,8191},{47,53,71,211,383,421,751,1531,8191,16381}] (by decide +kernel) ⟨hc2946,hc3276,True.intro⟩

theorem hc3278 : searchClosed 49 12 {47,53,71,211,383,421,751,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,421,751,1531}) [{47,53,71,211,383,421,751,1531},{47,53,71,211,383,421,751,1531,6007},{47,53,71,211,383,421,751,1531,8191}] (by decide +kernel) ⟨hc2717,hc2814,hc3277,True.intro⟩

theorem hc3279 : searchClosed 50 11 {47,53,71,211,383,421,751,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,383,421,751,1531}) [{47,53,71,211,383,421,751,1531}] (by decide +kernel) ⟨hc3278,True.intro⟩

theorem hc3280 : searchClosed 51 10 {47,53,71,211,383,421,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,383,421,751}) [{47,53,71,211,383,421,751},{47,53,71,211,383,421,751,1531}] (by decide +kernel) ⟨hc2694,hc3279,True.intro⟩

theorem hc3281 : searchClosed 52 9 {47,53,71,211,383,421}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,383,421}) [{47,53,71,211,383,421},{47,53,71,211,383,421,751}] (by decide +kernel) ⟨hc2681,hc3280,True.intro⟩

theorem hc3282 : searchClosed 53 8 {47,53,71,211}=true := close_split (k:=52) (L:=8) (P:={47,53,71,211}) [{47,53,71,211},{47,53,71,211,281},{47,53,71,211,283},{47,53,71,211,383},{47,53,71,211,421},{47,53,71,211,281,283},{47,53,71,211,281,421},{47,53,71,211,283,383},{47,53,71,211,283,421},{47,53,71,211,383,421}] (by decide +kernel) ⟨hc2134,hc2138,hc2188,hc2236,hc2279,hc2506,hc2544,hc2614,hc2645,hc3281,True.intro⟩

theorem hc3283 : searchClosed 48 13 {47,53,71,191,211}=true := by decide +kernel

theorem hc3284 : searchClosed 48 13 {47,53,71,191,211,6673}=true := by decide +kernel

theorem hc3285 : searchClosed 48 13 {47,53,71,191,211,8191}=true := by decide +kernel

theorem hc3286 : searchClosed 48 13 {47,53,71,191,211,6673,8191}=true := by decide +kernel

theorem hc3287 : searchClosed 49 12 {47,53,71,191,211}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,211}) [{47,53,71,191,211},{47,53,71,191,211,6673},{47,53,71,191,211,8191},{47,53,71,191,211,6673,8191}] (by decide +kernel) ⟨hc3283,hc3284,hc3285,hc3286,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
