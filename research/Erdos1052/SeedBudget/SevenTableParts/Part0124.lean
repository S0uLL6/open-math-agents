import SeedBudget.SevenTableParts.Part0123

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2208 : searchClosed 48 13 {47,53,71,211,383,751,8191}=true := by decide +kernel

theorem hc2209 : searchClosed 48 13 {47,53,71,211,383,751,6007,8191}=true := by decide +kernel

theorem hc2210 : searchClosed 49 12 {47,53,71,211,383,751}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,751}) [{47,53,71,211,383,751},{47,53,71,211,383,751,6007},{47,53,71,211,383,751,8191},{47,53,71,211,383,751,6007,8191}] (by decide +kernel) ⟨hc2206,hc2207,hc2208,hc2209,True.intro⟩

theorem hc2211 : searchClosed 50 11 {47,53,71,211,383,751}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,383,751}) [{47,53,71,211,383,751}] (by decide +kernel) ⟨hc2210,True.intro⟩

theorem hc2212 : searchClosed 48 13 {47,53,71,211,383,751,1531}=true := by decide +kernel

theorem hc2213 : searchClosed 48 13 {47,53,71,211,383,751,1531,6007}=true := by decide +kernel

theorem hc2214 : searchClosed 48 13 {47,53,71,211,383,751,1531,8191}=true := by decide +kernel

theorem hc2215 : searchClosed 48 13 {47,53,71,211,383,751,1531,6007,8191}=true := by decide +kernel

theorem hc2216 : searchClosed 49 12 {47,53,71,211,383,751,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,751,1531}) [{47,53,71,211,383,751,1531},{47,53,71,211,383,751,1531,6007},{47,53,71,211,383,751,1531,8191},{47,53,71,211,383,751,1531,6007,8191}] (by decide +kernel) ⟨hc2212,hc2213,hc2214,hc2215,True.intro⟩

theorem hc2217 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061}=true := by decide +kernel

theorem hc2218 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061,6007}=true := by decide +kernel

theorem hc2219 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061,6121}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
