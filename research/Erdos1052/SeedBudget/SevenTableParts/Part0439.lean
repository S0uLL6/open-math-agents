import SeedBudget.SevenTableParts.Part0438

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5028 : searchClosed 48 13 {47,53,127,191,211,383,751,2297,6007}=true := by decide +kernel

theorem hc5029 : searchClosed 48 13 {47,53,127,191,211,383,751,2297,8191}=true := by decide +kernel

theorem hc5030 : searchClosed 48 13 {47,53,127,191,211,383,751,2297,6007,8191}=true := by decide +kernel

theorem hc5031 : searchClosed 49 12 {47,53,127,191,211,383,751,2297}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,2297}) [{47,53,127,191,211,383,751,2297},{47,53,127,191,211,383,751,2297,6007},{47,53,127,191,211,383,751,2297,8191},{47,53,127,191,211,383,751,2297,6007,8191}] (by decide +kernel) ⟨hc5027,hc5028,hc5029,hc5030,True.intro⟩

theorem hc5032 : searchClosed 48 13 {47,53,127,191,211,383,751,2531}=true := by decide +kernel

theorem hc5033 : searchClosed 48 13 {47,53,127,191,211,383,751,2531,6007}=true := by decide +kernel

theorem hc5034 : searchClosed 48 13 {47,53,127,191,211,383,751,2531,8191}=true := by decide +kernel

theorem hc5035 : searchClosed 48 13 {47,53,127,191,211,383,751,2531,6007,8191}=true := by decide +kernel

theorem hc5036 : searchClosed 49 12 {47,53,127,191,211,383,751,2531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,751,2531}) [{47,53,127,191,211,383,751,2531},{47,53,127,191,211,383,751,2531,6007},{47,53,127,191,211,383,751,2531,8191},{47,53,127,191,211,383,751,2531,6007,8191}] (by decide +kernel) ⟨hc5032,hc5033,hc5034,hc5035,True.intro⟩

theorem hc5037 : searchClosed 50 11 {47,53,127,191,211,383,751}=true := close_split (k:=49) (L:=11) (P:={47,53,127,191,211,383,751}) [{47,53,127,191,211,383,751},{47,53,127,191,211,383,751,2297},{47,53,127,191,211,383,751,2531}] (by decide +kernel) ⟨hc5026,hc5031,hc5036,True.intro⟩

theorem hc5038 : searchClosed 48 13 {47,53,127,191,211,383,751,1523}=true := by decide +kernel

theorem hc5039 : searchClosed 48 13 {47,53,127,191,211,383,751,1523,6007}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
