import SeedBudget.SevenTableParts.Part0318

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc3300 : searchClosed 51 10 {47,53,71,191,211,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,191,211,751}) [{47,53,71,191,211,751}] (by decide +kernel) ⟨hc3299,True.intro⟩

theorem hc3301 : searchClosed 52 9 {47,53,71,191,211}=true := close_split (k:=51) (L:=9) (P:={47,53,71,191,211}) [{47,53,71,191,211},{47,53,71,191,211,751}] (by decide +kernel) ⟨hc3289,hc3300,True.intro⟩

theorem hc3302 : searchClosed 53 8 {47,53,71,191,211}=true := close_split (k:=52) (L:=8) (P:={47,53,71,191,211}) [{47,53,71,191,211}] (by decide +kernel) ⟨hc3301,True.intro⟩

theorem hc3303 : searchClosed 54 7 {47,53,71}=true := close_split (k:=53) (L:=7) (P:={47,53,71}) [{47,53,71},{47,53,71,191},{47,53,71,211},{47,53,71,191,211}] (by decide +kernel) ⟨hc2044,hc2105,hc3282,hc3302,True.intro⟩

theorem hc3304 : searchClosed 53 8 {47,53,107}=true := by decide +kernel

theorem hc3305 : searchClosed 52 9 {47,53,107,211}=true := by decide +kernel

theorem hc3306 : searchClosed 52 9 {47,53,107,211,421}=true := by decide +kernel

theorem hc3307 : searchClosed 53 8 {47,53,107,211}=true := close_split (k:=52) (L:=8) (P:={47,53,107,211}) [{47,53,107,211},{47,53,107,211,421}] (by decide +kernel) ⟨hc3305,hc3306,True.intro⟩

theorem hc3308 : searchClosed 54 7 {47,53,107}=true := close_split (k:=53) (L:=7) (P:={47,53,107}) [{47,53,107},{47,53,107,211}] (by decide +kernel) ⟨hc3304,hc3307,True.intro⟩

theorem hc3309 : searchClosed 51 10 {47,53,127}=true := by decide +kernel

theorem hc3310 : searchClosed 51 10 {47,53,127,563}=true := by decide +kernel

theorem hc3311 : searchClosed 51 10 {47,53,127,751}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
