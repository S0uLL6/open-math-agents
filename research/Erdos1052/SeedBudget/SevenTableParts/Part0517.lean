import SeedBudget.SevenTableParts.Part0516

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc5772 : searchClosed 48 13 {47,53,127,191,211,383,421,563,1531,8191}=true := close_split (k:=47) (L:=13) (P:={47,53,127,191,211,383,421,563,1531,8191}) [{47,53,127,191,211,383,421,563,1531,8191},{47,53,127,191,211,383,421,563,1531,8191,9007},{47,53,127,191,211,383,421,563,1531,8191,16381},{47,53,127,191,211,383,421,563,1531,8191,9007,16381}] (by decide +kernel) ⟨hc5743,hc5754,hc5760,hc5771,True.intro⟩

theorem hc5773 : searchClosed 49 12 {47,53,127,191,211,383,421,563,1531}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,421,563,1531}) [{47,53,127,191,211,383,421,563,1531},{47,53,127,191,211,383,421,563,1531,8191}] (by decide +kernel) ⟨hc5742,hc5772,True.intro⟩

theorem hc5774 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251}=true := by decide +kernel

theorem hc5775 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,72031}=true := by decide +kernel

theorem hc5776 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,131071}=true := by decide +kernel

theorem hc5777 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,72031,131071}=true := by decide +kernel

theorem hc5778 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,2251}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,2251}) [{47,53,127,191,211,383,421,563,1531,2251},{47,53,127,191,211,383,421,563,1531,2251,72031},{47,53,127,191,211,383,421,563,1531,2251,131071},{47,53,127,191,211,383,421,563,1531,2251,72031,131071}] (by decide +kernel) ⟨hc5774,hc5775,hc5776,hc5777,True.intro⟩

theorem hc5779 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,48991}=true := by decide +kernel

theorem hc5780 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,48991,72031}=true := by decide +kernel

theorem hc5781 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,48991,131071}=true := by decide +kernel

theorem hc5782 : searchClosed 44 17 {47,53,127,191,211,383,421,563,1531,2251,48991,72031,131071}=true := by decide +kernel

theorem hc5783 : searchClosed 45 16 {47,53,127,191,211,383,421,563,1531,2251,48991}=true := close_split (k:=44) (L:=16) (P:={47,53,127,191,211,383,421,563,1531,2251,48991}) [{47,53,127,191,211,383,421,563,1531,2251,48991},{47,53,127,191,211,383,421,563,1531,2251,48991,72031},{47,53,127,191,211,383,421,563,1531,2251,48991,131071},{47,53,127,191,211,383,421,563,1531,2251,48991,72031,131071}] (by decide +kernel) ⟨hc5779,hc5780,hc5781,hc5782,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
