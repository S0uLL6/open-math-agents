import SeedBudget.SevenTableParts.Part0454

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5160 : searchClosed 49 12 {47,53,127,191,211,383,751,761,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,761,1531}) [{47,53,127,191,211,383,751,761,1531},{47,53,127,191,211,383,751,761,1531,6007},{47,53,127,191,211,383,751,761,1531,8191},{47,53,127,191,211,383,751,761,1531,6007,8191}] (by decide +kernel) ⟨hc5156,hc5157,hc5158,hc5159,True.intro⟩

theorem hc5161 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,3061}=true := by decide +kernel

theorem hc5162 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,3061,6007}=true := by decide +kernel

theorem hc5163 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,3061,6121}=true := by decide +kernel

theorem hc5164 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,3061,8191}=true := by decide +kernel

theorem hc5165 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,3061,6007,6121}=true := by decide +kernel

theorem hc5166 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,3061,6007,8191}=true := by decide +kernel

theorem hc5167 : searchClosed 47 14 {47,53,127,191,211,383,751,761,1531,3061,6121,8191}=true := by decide +kernel

theorem hc5168 : searchClosed 47 14 {47,53,127,191,211,383,751,761,1531,3061,6121,8191,12241}=true := by decide +kernel

theorem hc5169 : searchClosed 47 14 {47,53,127,191,211,383,751,761,1531,3061,6121,8191,16381}=true := by decide +kernel

theorem hc5170 : searchClosed 47 14 {47,53,127,191,211,383,751,761,1531,3061,6121,8191,12241,16381}=true := by decide +kernel

theorem hc5171 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,3061,6121,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,751,761,1531,3061,6121,8191}) [{47,53,127,191,211,383,751,761,1531,3061,6121,8191},{47,53,127,191,211,383,751,761,1531,3061,6121,8191,12241},{47,53,127,191,211,383,751,761,1531,3061,6121,8191,16381},{47,53,127,191,211,383,751,761,1531,3061,6121,8191,12241,16381}] (by decide +kernel) ⟨hc5167,hc5168,hc5169,hc5170,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
