import SeedBudget.SevenTableParts.Part1613

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc9198 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,776221}=true := by decide +kernel
theorem hc9199 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,783421}=true := by decide +kernel
theorem hc9200 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,783421}=true := close_split (k:=40) (L:=20) (P:={47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,783421}) [{47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,783421}] (by decide +kernel) ⟨hc9199,True.intro⟩
theorem hc9201 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,862207}=true := by decide +kernel
theorem hc9202 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,948091}=true := by decide +kernel
theorem hc9203 : searchClosed 40 21 {47,53,127,191,211,383,421,563,1531,3061,6121,8191,12241,388111,391711,524287,1048447}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
