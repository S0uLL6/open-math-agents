import SeedBudget.SevenTableParts.Part0122

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2184 : searchClosed 48 13 {47,53,71,211,283,751,1697,6007,8191}=true := by decide +kernel

theorem hc2185 : searchClosed 49 12 {47,53,71,211,283,751,1697}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,283,751,1697}) [{47,53,71,211,283,751,1697},{47,53,71,211,283,751,1697,6007},{47,53,71,211,283,751,1697,8191},{47,53,71,211,283,751,1697,6007,8191}] (by decide +kernel) ⟨hc2181,hc2182,hc2183,hc2184,True.intro⟩

theorem hc2186 : searchClosed 50 11 {47,53,71,211,283,751,1697}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,283,751,1697}) [{47,53,71,211,283,751,1697}] (by decide +kernel) ⟨hc2185,True.intro⟩

theorem hc2187 : searchClosed 51 10 {47,53,71,211,283,751}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,283,751}) [{47,53,71,211,283,751},{47,53,71,211,283,751,1697}] (by decide +kernel) ⟨hc2180,hc2186,True.intro⟩

theorem hc2188 : searchClosed 52 9 {47,53,71,211,283}=true := close_split (k:=51) (L:=9) (P:={47,53,71,211,283}) [{47,53,71,211,283},{47,53,71,211,283,563},{47,53,71,211,283,751}] (by decide +kernel) ⟨hc2149,hc2161,hc2187,True.intro⟩

theorem hc2189 : searchClosed 50 11 {47,53,71,211,383}=true := by decide +kernel

theorem hc2190 : searchClosed 48 13 {47,53,71,211,383,1531}=true := by decide +kernel

theorem hc2191 : searchClosed 48 13 {47,53,71,211,383,1531,6673}=true := by decide +kernel

theorem hc2192 : searchClosed 48 13 {47,53,71,211,383,1531,8191}=true := by decide +kernel

theorem hc2193 : searchClosed 48 13 {47,53,71,211,383,1531,6673,8191}=true := by decide +kernel

theorem hc2194 : searchClosed 49 12 {47,53,71,211,383,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,1531}) [{47,53,71,211,383,1531},{47,53,71,211,383,1531,6673},{47,53,71,211,383,1531,8191},{47,53,71,211,383,1531,6673,8191}] (by decide +kernel) ⟨hc2190,hc2191,hc2192,hc2193,True.intro⟩

theorem hc2195 : searchClosed 48 13 {47,53,71,211,383,1531,3061}=true := by decide +kernel

theorem hc2196 : searchClosed 48 13 {47,53,71,211,383,1531,3061,6121}=true := by decide +kernel

theorem hc2197 : searchClosed 48 13 {47,53,71,211,383,1531,3061,6673}=true := by decide +kernel

theorem hc2198 : searchClosed 48 13 {47,53,71,211,383,1531,3061,8191}=true := by decide +kernel

theorem hc2199 : searchClosed 48 13 {47,53,71,211,383,1531,3061,6121,6673}=true := by decide +kernel

theorem hc2200 : searchClosed 48 13 {47,53,71,211,383,1531,3061,6121,8191}=true := by decide +kernel

theorem hc2201 : searchClosed 48 13 {47,53,71,211,383,1531,3061,6673,8191}=true := by decide +kernel

theorem hc2202 : searchClosed 48 13 {47,53,71,211,383,1531,3061,6121,6673,8191}=true := by decide +kernel

theorem hc2203 : searchClosed 49 12 {47,53,71,211,383,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,71,211,383,1531,3061}) [{47,53,71,211,383,1531,3061},{47,53,71,211,383,1531,3061,6121},{47,53,71,211,383,1531,3061,6673},{47,53,71,211,383,1531,3061,8191},{47,53,71,211,383,1531,3061,6121,6673},{47,53,71,211,383,1531,3061,6121,8191},{47,53,71,211,383,1531,3061,6673,8191},{47,53,71,211,383,1531,3061,6121,6673,8191}] (by decide +kernel) ⟨hc2195,hc2196,hc2197,hc2198,hc2199,hc2200,hc2201,hc2202,True.intro⟩

theorem hc2204 : searchClosed 50 11 {47,53,71,211,383,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,71,211,383,1531}) [{47,53,71,211,383,1531},{47,53,71,211,383,1531,3061}] (by decide +kernel) ⟨hc2194,hc2203,True.intro⟩

theorem hc2205 : searchClosed 51 10 {47,53,71,211,383}=true := close_split (k:=50) (L:=10) (P:={47,53,71,211,383}) [{47,53,71,211,383},{47,53,71,211,383,1531}] (by decide +kernel) ⟨hc2189,hc2204,True.intro⟩

theorem hc2206 : searchClosed 48 13 {47,53,71,211,383,751}=true := by decide +kernel

theorem hc2207 : searchClosed 48 13 {47,53,71,211,383,751,6007}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
