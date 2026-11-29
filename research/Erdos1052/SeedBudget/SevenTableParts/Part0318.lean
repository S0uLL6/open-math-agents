import SeedBudget.SevenTableParts.Part0317

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3288 : searchClosed 50 11 {47,53,71,191,211}=true := close_split (k:=49) (L:=11) (P:={47,53,71,191,211}) [{47,53,71,191,211}] (by decide +kernel) ⟨hc3287,True.intro⟩

theorem hc3289 : searchClosed 51 10 {47,53,71,191,211}=true := close_split (k:=50) (L:=10) (P:={47,53,71,191,211}) [{47,53,71,191,211}] (by decide +kernel) ⟨hc3288,True.intro⟩

theorem hc3290 : searchClosed 48 13 {47,53,71,191,211,751}=true := by decide +kernel

theorem hc3291 : searchClosed 48 13 {47,53,71,191,211,751,6007}=true := by decide +kernel

theorem hc3292 : searchClosed 47 14 {47,53,71,191,211,751,8191}=true := by decide +kernel

theorem hc3293 : searchClosed 47 14 {47,53,71,191,211,751,8191,16381}=true := by decide +kernel

theorem hc3294 : searchClosed 48 13 {47,53,71,191,211,751,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,191,211,751,8191}) [{47,53,71,191,211,751,8191},{47,53,71,191,211,751,8191,16381}] (by decide +kernel) ⟨hc3292,hc3293,True.intro⟩

theorem hc3295 : searchClosed 47 14 {47,53,71,191,211,751,6007,8191}=true := by decide +kernel

theorem hc3296 : searchClosed 47 14 {47,53,71,191,211,751,6007,8191,16381}=true := by decide +kernel

theorem hc3297 : searchClosed 48 13 {47,53,71,191,211,751,6007,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,191,211,751,6007,8191}) [{47,53,71,191,211,751,6007,8191},{47,53,71,191,211,751,6007,8191,16381}] (by decide +kernel) ⟨hc3295,hc3296,True.intro⟩

theorem hc3298 : searchClosed 49 12 {47,53,71,191,211,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,191,211,751}) [{47,53,71,191,211,751},{47,53,71,191,211,751,6007},{47,53,71,191,211,751,8191},{47,53,71,191,211,751,6007,8191}] (by decide +kernel) ⟨hc3290,hc3291,hc3294,hc3297,True.intro⟩

theorem hc3299 : searchClosed 50 11 {47,53,71,191,211,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,191,211,751}) [{47,53,71,191,211,751}] (by decide +kernel) ⟨hc3298,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
