import SeedBudget.SevenTableParts.Part0124

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2220 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061,8191}=true := by decide +kernel

theorem hc2221 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061,6007,6121}=true := by decide +kernel

theorem hc2222 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc2223 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc2224 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc2225 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc2226 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc2227 : searchClosed 48 13 {47,53,71,211,383,751,1531,3061,6121,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,71,211,383,751,1531,3061,6121,8191}) [{47,53,71,211,383,751,1531,3061,6121,8191},{47,53,71,211,383,751,1531,3061,6121,8191,12241},{47,53,71,211,383,751,1531,3061,6121,8191,16381},{47,53,71,211,383,751,1531,3061,6121,8191,12241,16381}] (by decide +kernel) ⟨hc2223,hc2224,hc2225,hc2226,True.intro⟩

theorem hc2228 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6007,6121,8191}=true := by decide +kernel

theorem hc2229 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6007,6121,8191,12241}=true := by decide +kernel

theorem hc2230 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6007,6121,8191,16381}=true := by decide +kernel

theorem hc2231 : searchClosed 47 14 {47,53,71,211,383,751,1531,3061,6007,6121,8191,12241,16381}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
