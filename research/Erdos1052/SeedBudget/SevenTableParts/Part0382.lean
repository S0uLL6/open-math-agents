import SeedBudget.SevenTableParts.Part0381

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4248 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4249 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4250 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,6143,8191}=true := by decide +kernel

theorem hc4251 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,5051,6121,8191}=true := by decide +kernel

theorem hc4252 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc4253 : searchClosed 49 12 {47,53,127,211,383,421,563,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,211,383,421,563,1531,3061}) [{47,53,127,211,383,421,563,1531,3061},{47,53,127,211,383,421,563,1531,3061,5051},{47,53,127,211,383,421,563,1531,3061,6121},{47,53,127,211,383,421,563,1531,3061,6143},{47,53,127,211,383,421,563,1531,3061,8191},{47,53,127,211,383,421,563,1531,3061,5051,6121},{47,53,127,211,383,421,563,1531,3061,5051,8191},{47,53,127,211,383,421,563,1531,3061,6121,6143},{47,53,127,211,383,421,563,1531,3061,6121,8191},{47,53,127,211,383,421,563,1531,3061,6143,8191},{47,53,127,211,383,421,563,1531,3061,5051,6121,8191},{47,53,127,211,383,421,563,1531,3061,6121,6143,8191}] (by decide +kernel) ⟨hc4241,hc4242,hc4243,hc4244,hc4245,hc4246,hc4247,hc4248,hc4249,hc4250,hc4251,hc4252,True.intro⟩

theorem hc4254 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,2251,3061}=true := by decide +kernel

theorem hc4255 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,2251,3061,5051}=true := by decide +kernel

theorem hc4256 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,2251,3061,6121}=true := by decide +kernel

theorem hc4257 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,2251,3061,6143}=true := by decide +kernel

theorem hc4258 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,2251,3061,8191}=true := by decide +kernel

theorem hc4259 : searchClosed 48 13 {47,53,127,211,383,421,563,1531,2251,3061,5051,6121}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
