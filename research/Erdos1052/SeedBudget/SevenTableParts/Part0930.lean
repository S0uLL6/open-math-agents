import SeedBudget.SevenTableParts.Part0929

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset
open Erdos1052SeedBudget.HalfForest (spent available)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem hc6726 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,144061,388111}=true := by decide +kernel

theorem hc6727 : searchClosed 42 19 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,144061,524287}=true := by decide +kernel

theorem hc6728 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,144061,388111,524287}=true := by decide +kernel

theorem hc6729 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,144061,388111,524287,776221}=true := by decide +kernel

theorem hc6730 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,144061,388111,524287,1048573}=true := by decide +kernel

theorem hc6731 : searchClosed 41 20 {47,53,127,191,211,383,421,563,1531,2251,8191,16381,48991,53887,72031,107773,144061,388111,524287,776221,1048573}=true := by decide +kernel
end SevenWindow
end Erdos1052SeedBudget
