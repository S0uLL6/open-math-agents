import SeedBudget.SevenTableParts.Part0444

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5076 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6007,6143}=true := by decide +kernel

theorem hc5077 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6007,8191}=true := by decide +kernel

theorem hc5078 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6121,6143}=true := by decide +kernel

theorem hc5079 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191}=true := by decide +kernel

theorem hc5080 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191,9011}=true := by decide +kernel

theorem hc5081 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc5082 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc5083 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191,9011,12241}=true := by decide +kernel

theorem hc5084 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191,9011,16381}=true := by decide +kernel

theorem hc5085 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc5086 : searchClosed 47 14 {47,53,127,191,211,383,751,1531,3061,6121,8191,9011,12241,16381}=true := by decide +kernel

theorem hc5087 : searchClosed 48 13 {47,53,127,191,211,383,751,1531,3061,6121,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,751,1531,3061,6121,8191}) [{47,53,127,191,211,383,751,1531,3061,6121,8191},{47,53,127,191,211,383,751,1531,3061,6121,8191,9011},{47,53,127,191,211,383,751,1531,3061,6121,8191,12241},{47,53,127,191,211,383,751,1531,3061,6121,8191,16381},{47,53,127,191,211,383,751,1531,3061,6121,8191,9011,12241},{47,53,127,191,211,383,751,1531,3061,6121,8191,9011,16381},{47,53,127,191,211,383,751,1531,3061,6121,8191,12241,16381},{47,53,127,191,211,383,751,1531,3061,6121,8191,9011,12241,16381}] (by decide +kernel) ⟨hc5079,hc5080,hc5081,hc5082,hc5083,hc5084,hc5085,hc5086,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
