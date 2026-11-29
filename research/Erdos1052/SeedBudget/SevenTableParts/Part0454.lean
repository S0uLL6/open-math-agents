import SeedBudget.SevenTableParts.Part0453

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5148 : searchClosed 50 11 {47,53,127,191,211,383,761,1531}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,761,1531}) [{47,53,127,191,211,383,761,1531},{47,53,127,191,211,383,761,1531,3061}] (by decide +kernel) ⟨hc5142,hc5147,True.intro⟩

theorem hc5149 : searchClosed 51 10 {47,53,127,191,211,383,761}=true := close_split (k:=50) (L:=10) (P:={47,53,127,191,211,383,761}) [{47,53,127,191,211,383,761},{47,53,127,191,211,383,761,1531}] (by decide +kernel) ⟨hc5141,hc5148,True.intro⟩

theorem hc5150 : searchClosed 48 13 {47,53,127,191,211,383,751,761}=true := by decide +kernel

theorem hc5151 : searchClosed 48 13 {47,53,127,191,211,383,751,761,6007}=true := by decide +kernel

theorem hc5152 : searchClosed 48 13 {47,53,127,191,211,383,751,761,8191}=true := by decide +kernel

theorem hc5153 : searchClosed 48 13 {47,53,127,191,211,383,751,761,6007,8191}=true := by decide +kernel

theorem hc5154 : searchClosed 49 12 {47,53,127,191,211,383,751,761}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,761}) [{47,53,127,191,211,383,751,761},{47,53,127,191,211,383,751,761,6007},{47,53,127,191,211,383,751,761,8191},{47,53,127,191,211,383,751,761,6007,8191}] (by decide +kernel) ⟨hc5150,hc5151,hc5152,hc5153,True.intro⟩

theorem hc5155 : searchClosed 50 11 {47,53,127,191,211,383,751,761}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,751,761}) [{47,53,127,191,211,383,751,761}] (by decide +kernel) ⟨hc5154,True.intro⟩

theorem hc5156 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531}=true := by decide +kernel

theorem hc5157 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,6007}=true := by decide +kernel

theorem hc5158 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,8191}=true := by decide +kernel

theorem hc5159 : searchClosed 48 13 {47,53,127,191,211,383,751,761,1531,6007,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
