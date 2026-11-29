import SeedBudget.SevenTableParts.Part0432

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc4956 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,6121}=true := by decide +kernel

theorem hc4957 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,6143}=true := by decide +kernel

theorem hc4958 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,8191}=true := by decide +kernel

theorem hc4959 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,4583,6121}=true := by decide +kernel

theorem hc4960 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,4583,8191}=true := by decide +kernel

theorem hc4961 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,6121,6143}=true := by decide +kernel

theorem hc4962 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,6121,8191}=true := by decide +kernel

theorem hc4963 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,6143,8191}=true := by decide +kernel

theorem hc4964 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,4583,6121,8191}=true := by decide +kernel

theorem hc4965 : searchClosed 48 13 {47,53,127,191,211,383,1531,3061,6121,6143,8191}=true := by decide +kernel

theorem hc4966 : searchClosed 49 12 {47,53,127,191,211,383,1531,3061}=true := close_split (k:=48) (L:=12) (P:={47,53,127,191,211,383,1531,3061}) [{47,53,127,191,211,383,1531,3061},{47,53,127,191,211,383,1531,3061,4583},{47,53,127,191,211,383,1531,3061,6121},{47,53,127,191,211,383,1531,3061,6143},{47,53,127,191,211,383,1531,3061,8191},{47,53,127,191,211,383,1531,3061,4583,6121},{47,53,127,191,211,383,1531,3061,4583,8191},{47,53,127,191,211,383,1531,3061,6121,6143},{47,53,127,191,211,383,1531,3061,6121,8191},{47,53,127,191,211,383,1531,3061,6143,8191},{47,53,127,191,211,383,1531,3061,4583,6121,8191},{47,53,127,191,211,383,1531,3061,6121,6143,8191}] (by decide +kernel) ⟨hc4954,hc4955,hc4956,hc4957,hc4958,hc4959,hc4960,hc4961,hc4962,hc4963,hc4964,hc4965,True.intro⟩

theorem hc4967 : searchClosed 49 12 {47,53,127,191,211,383,1531,2531,3061}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
