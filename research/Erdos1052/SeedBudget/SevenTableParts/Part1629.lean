import SeedBudget.SevenTableParts.Part1628

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9324 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,862207}=true := by decide +kernel
theorem hc9325 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,948091}=true := by decide +kernel
theorem hc9326 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221}=true := close_split (k:=41) (L:=19) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,862207},{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,262111,524221,948091}] (by decide +kernel) ⟨hc9323,hc9324,hc9325,True.intro⟩
end SevenWindow
end Erdos1052SeedBudget
