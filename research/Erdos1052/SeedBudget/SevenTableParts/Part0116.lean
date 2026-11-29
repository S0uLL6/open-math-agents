import SeedBudget.SevenTableParts.Part0115

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc2028 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,8191}=true := by decide +kernel

theorem hc2029 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007,6121}=true := by decide +kernel

theorem hc2030 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007,6781}=true := by decide +kernel

theorem hc2031 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007,8191}=true := by decide +kernel

theorem hc2032 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6121,6781}=true := by decide +kernel

theorem hc2033 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6121,8191}=true := by decide +kernel

theorem hc2034 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6781,8191}=true := by decide +kernel

theorem hc2035 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007,6121,6781}=true := by decide +kernel

theorem hc2036 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007,6121,8191}=true := by decide +kernel

theorem hc2037 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007,6781,8191}=true := by decide +kernel

theorem hc2038 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6121,6781,8191}=true := by decide +kernel

theorem hc2039 : searchClosed 48 13 {47,53,71,283,383,751,1531,3061,3391,6007,6121,6781,8191}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
