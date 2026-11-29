import SeedBudget.SevenTableParts.Part0849

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6600 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,107773,144061,195967,388111}=true := by decide +kernel

theorem hc6601 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,107773,144061,195967,524287}=true := by decide +kernel

theorem hc6602 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,107773,144061,195967,388111,524287}=true := by decide +kernel

theorem hc6603 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,107773,144061,195967,388111,524287,776221}=true := by decide +kernel

theorem hc6604 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,107773,144061,195967,388111,524287,1048573}=true := by decide +kernel

theorem hc6605 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,53887,72031,107773,144061,195967,388111,524287,776221,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
