import SeedBudget.SevenTableParts.Part1764

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc10078 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,783421,1048447}=true := close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,783421,1048447}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,783421,1048447},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,783421,1048447,2096893}] (by decide +kernel) ⟨hc10076,hc10077,True.intro⟩
theorem hc10079 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,131071,391711,862207,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
