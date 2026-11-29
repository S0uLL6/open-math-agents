import SeedBudget.SevenTableParts.Part0319

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3312 : searchClosed 51 10 {47,53,127,761}=true := by decide +kernel

theorem hc3313 : searchClosed 51 10 {47,53,127,863}=true := by decide +kernel

theorem hc3314 : searchClosed 51 10 {47,53,127,953}=true := by decide +kernel

theorem hc3315 : searchClosed 51 10 {47,53,127,563,761}=true := by decide +kernel

theorem hc3316 : searchClosed 51 10 {47,53,127,563,953}=true := by decide +kernel

theorem hc3317 : searchClosed 51 10 {47,53,127,751,761}=true := by decide +kernel

theorem hc3318 : searchClosed 51 10 {47,53,127,751,863}=true := by decide +kernel

theorem hc3319 : searchClosed 51 10 {47,53,127,751,953}=true := by decide +kernel

theorem hc3320 : searchClosed 51 10 {47,53,127,761,953}=true := by decide +kernel

theorem hc3321 : searchClosed 51 10 {47,53,127,751,761,953}=true := by decide +kernel

theorem hc3322 : searchClosed 52 9 {47,53,127}=true := close_split (k:=51) (L:=9) (P:={47,53,127}) [{47,53,127},{47,53,127,563},{47,53,127,751},{47,53,127,761},{47,53,127,863},{47,53,127,953},{47,53,127,563,761},{47,53,127,563,953},{47,53,127,751,761},{47,53,127,751,863},{47,53,127,751,953},{47,53,127,761,953},{47,53,127,751,761,953}] (by decide +kernel) ⟨hc3309,hc3310,hc3311,hc3312,hc3313,hc3314,hc3315,hc3316,hc3317,hc3318,hc3319,hc3320,hc3321,True.intro⟩

theorem hc3323 : searchClosed 50 11 {47,53,127,281}=true := by decide +kernel

theorem hc3324 : searchClosed 50 11 {47,53,127,281,1123}=true := by decide +kernel

theorem hc3325 : searchClosed 50 11 {47,53,127,281,1151}=true := by decide +kernel

theorem hc3326 : searchClosed 50 11 {47,53,127,281,1523}=true := by decide +kernel

theorem hc3327 : searchClosed 50 11 {47,53,127,281,1907}=true := by decide +kernel

theorem hc3328 : searchClosed 50 11 {47,53,127,281,1123,1151}=true := by decide +kernel

theorem hc3329 : searchClosed 50 11 {47,53,127,281,1123,1523}=true := by decide +kernel

theorem hc3330 : searchClosed 50 11 {47,53,127,281,1123,1907}=true := by decide +kernel

theorem hc3331 : searchClosed 51 10 {47,53,127,281}=true := close_split (k:=50) (L:=10) (P:={47,53,127,281}) [{47,53,127,281},{47,53,127,281,1123},{47,53,127,281,1151},{47,53,127,281,1523},{47,53,127,281,1907},{47,53,127,281,1123,1151},{47,53,127,281,1123,1523},{47,53,127,281,1123,1907}] (by decide +kernel) ⟨hc3323,hc3324,hc3325,hc3326,hc3327,hc3328,hc3329,hc3330,True.intro⟩

theorem hc3332 : searchClosed 50 11 {47,53,127,281,761}=true := by decide +kernel

theorem hc3333 : searchClosed 50 11 {47,53,127,281,761,1123}=true := by decide +kernel

theorem hc3334 : searchClosed 51 10 {47,53,127,281,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,281,761}) [{47,53,127,281,761},{47,53,127,281,761,1123}] (by decide +kernel) ⟨hc3332,hc3333,True.intro⟩

theorem hc3335 : searchClosed 51 10 {47,53,127,281,953}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
