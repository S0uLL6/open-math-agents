import SeedBudget.SevenTableParts.Part0125

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2232 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061,6007,6121,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,751,1531,3061,6007,6121,8191}) [{47,53,71,211,383,751,1531,3061,6007,6121,8191},{47,53,71,211,383,751,1531,3061,6007,6121,8191,12241},{47,53,71,211,383,751,1531,3061,6007,6121,8191,16381},{47,53,71,211,383,751,1531,3061,6007,6121,8191,12241,16381}] (by decide +kernel) ⟨hc2228,hc2229,hc2230,hc2231,True.intro⟩

theorem hc2233 : searchClosed 49 12 {47,53,71,211,383,751,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,751,1531,3061}) [{47,53,71,211,383,751,1531,3061},{47,53,71,211,383,751,1531,3061,6007},{47,53,71,211,383,751,1531,3061,6121},{47,53,71,211,383,751,1531,3061,8191},{47,53,71,211,383,751,1531,3061,6007,6121},{47,53,71,211,383,751,1531,3061,6007,8191},{47,53,71,211,383,751,1531,3061,6121,8191},{47,53,71,211,383,751,1531,3061,6007,6121,8191}] (by decide +kernel) ⟨hc2217,hc2218,hc2219,hc2220,hc2221,hc2222,hc2227,hc2232,True.intro⟩

theorem hc2234 : searchClosed 50 11 {47,53,71,211,383,751,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,383,751,1531}) [{47,53,71,211,383,751,1531},{47,53,71,211,383,751,1531,3061}] (by decide +kernel) ⟨hc2216,hc2233,True.intro⟩

theorem hc2235 : searchClosed 51 10 {47,53,71,211,383,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,383,751}) [{47,53,71,211,383,751},{47,53,71,211,383,751,1531}] (by decide +kernel) ⟨hc2211,hc2234,True.intro⟩

theorem hc2236 : searchClosed 52 9 {47,53,71,211,383}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,383}) [{47,53,71,211,383},{47,53,71,211,383,751}] (by decide +kernel) ⟨hc2205,hc2235,True.intro⟩

theorem hc2237 : searchClosed 48 13 {47,53,71,211,421}=true := by decide +kernel

theorem hc2238 : searchClosed 48 13 {47,53,71,211,421,5051}=true := by decide +kernel

theorem hc2239 : searchClosed 48 13 {47,53,71,211,421,6143}=true := by decide +kernel

theorem hc2240 : searchClosed 48 13 {47,53,71,211,421,6673}=true := by decide +kernel

theorem hc2241 : searchClosed 48 13 {47,53,71,211,421,8191}=true := by decide +kernel

theorem hc2242 : searchClosed 48 13 {47,53,71,211,421,5051,6673}=true := by decide +kernel

theorem hc2243 : searchClosed 48 13 {47,53,71,211,421,5051,8191}=true := by decide +kernel

theorem hc2244 : searchClosed 48 13 {47,53,71,211,421,6143,6673}=true := by decide +kernel

theorem hc2245 : searchClosed 48 13 {47,53,71,211,421,6143,8191}=true := by decide +kernel

theorem hc2246 : searchClosed 48 13 {47,53,71,211,421,6673,8191}=true := by decide +kernel

theorem hc2247 : searchClosed 48 13 {47,53,71,211,421,5051,6673,8191}=true := by decide +kernel

theorem hc2248 : searchClosed 48 13 {47,53,71,211,421,6143,6673,8191}=true := by decide +kernel

theorem hc2249 : searchClosed 49 12 {47,53,71,211,421}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,421}) [{47,53,71,211,421},{47,53,71,211,421,5051},{47,53,71,211,421,6143},{47,53,71,211,421,6673},{47,53,71,211,421,8191},{47,53,71,211,421,5051,6673},{47,53,71,211,421,5051,8191},{47,53,71,211,421,6143,6673},{47,53,71,211,421,6143,8191},{47,53,71,211,421,6673,8191},{47,53,71,211,421,5051,6673,8191},{47,53,71,211,421,6143,6673,8191}] (by decide +kernel) ⟨hc2237,hc2238,hc2239,hc2240,hc2241,hc2242,hc2243,hc2244,hc2245,hc2246,hc2247,hc2248,True.intro⟩

theorem hc2250 : searchClosed 49 12 {47,53,71,211,421,3407}=true := by decide +kernel

theorem hc2251 : searchClosed 50 11 {47,53,71,211,421}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,421}) [{47,53,71,211,421},{47,53,71,211,421,3407}] (by decide +kernel) ⟨hc2249,hc2250,True.intro⟩

theorem hc2252 : searchClosed 51 10 {47,53,71,211,421}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,421}) [{47,53,71,211,421}] (by decide +kernel) ⟨hc2251,True.intro⟩

theorem hc2253 : searchClosed 48 13 {47,53,71,211,421,563}=true := by decide +kernel

theorem hc2254 : searchClosed 48 13 {47,53,71,211,421,563,8191}=true := by decide +kernel

theorem hc2255 : searchClosed 49 12 {47,53,71,211,421,563}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,421,563}) [{47,53,71,211,421,563},{47,53,71,211,421,563,8191}] (by decide +kernel) ⟨hc2253,hc2254,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
